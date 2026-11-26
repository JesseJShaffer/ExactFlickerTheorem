#!/usr/bin/env python3
"""
GRH29 Lane R2 Phase-1 High-Precision Falsification Probe (Pure Python stdlib + 60-digit Decimal):
Countercase-Proves-Forward-Case on #085 Cayley-Sphere Li-Keiper Growth AND
Universal Finite-Product Langlands-Selberg Additivity across Cyclotomic Fields Q(zeta_m).

Tests:
  Part 1: #085 Cayley reciprocity u(s) = 1 - 1/s, u(1-s) = 1/u(s), and off-line critical-strip
          zero quartet (rho, 1-rho, conj(rho), 1-conj(rho)) divergence:
          - sigma in {0.6, 0.75}, gamma in {14.1347, 50.0} (plus low-height {0.0, 0.5, 1.0})
          - n = 1..60, extended n = 1..500, Pigeonhole sector witnesses n in [N0, 6*N0],
            and perturbed xi(u) * Q_rho(u) crossover!
  Part 2: Exact finite Langlands product Li & Guinand-Weil additivity across cyclotomic fields
          Q(zeta_m) for m in {3, 4, 5, 8, 12}:
          - Primitive character decomposition chi* (distinguishing imprimitive chi mod 8, 12)
          - Exact Euler-factor & Weil prime-power sum additivity (p <= 200)
          - Exact 60-digit unit-disk power-series multiplication & liLogDerivCoeff additivity (n = 0..20)
          - Non-real pair cancellation (1 - u^n) + (1 - conj(u)^n) on chi5Order4 and actual zeros
  Part 3: Guardrails (RH-GUARD-20a, RH-GUARD-20b, RH-GUARD-20c).
"""

import json
import math
import time
from decimal import Decimal, getcontext
from pathlib import Path

getcontext().prec = 60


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


class DC:
    """60-digit Decimal complex number."""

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

    def pow_nat(self, n: int):
        res = DC(1, 0)
        base = self
        e = n
        while e > 0:
            if e & 1:
                res = res * base
            e >>= 1
            if e:
                base = base * base
        return res


def dec_cos_sin(x: Decimal):
    k = int((x / TWO_PI).to_integral_value())
    x = x - Decimal(k) * TWO_PI
    x2 = x * x
    c_sum = Decimal(1)
    s_sum = x
    c_term = Decimal(1)
    s_term = x
    n = 1
    while abs(c_term) > Decimal("1e-56") or abs(s_term) > Decimal("1e-56"):
        c_term = -c_term * x2 / Decimal((2 * n - 1) * (2 * n))
        s_term = -s_term * x2 / Decimal((2 * n) * (2 * n + 1))
        c_sum += c_term
        s_sum += s_term
        n += 1
    return c_sum, s_sum


def dec_atan2(y: Decimal, x: Decimal) -> float:
    return math.atan2(float(y), float(x))


def dc_exp(z: DC) -> DC:
    er = z.re.exp()
    c, s = dec_cos_sin(z.im)
    return DC(er * c, er * s)


def mobius_u(s: DC) -> DC:
    return DC(1) - DC(1) / s


def mobius_w(s: DC) -> DC:
    return (DC(1) - s) / s


# ---------------------------------------------------------------------------
# Power series arithmetic in C[[u]] up to degree D
# ---------------------------------------------------------------------------
def poly_mul_dc(A, B, deg):
    C = [DC(0, 0) for _ in range(deg + 1)]
    for i, a in enumerate(A):
        if a.re == 0 and a.im == 0:
            continue
        for j in range(min(len(B), deg + 1 - i)):
            C[i + j] = C[i + j] + a * B[j]
    return C


def log_deriv_series(H_ser, deg):
    """Compute c_n = [u^n] (H'(u) / H(u)) for n = 0 .. deg-1."""
    c = []
    h0 = H_ser[0]
    for n in range(deg):
        rhs = DC(n + 1, 0) * H_ser[n + 1]
        for j in range(n):
            rhs = rhs - c[j] * H_ser[n - j]
        c.append(rhs / h0)
    return c


# ---------------------------------------------------------------------------
# High-precision absorber evaluators & Taylor series at u = 0
# ---------------------------------------------------------------------------
def phi_xi_dec(u: Decimal) -> Decimal:
    e2u = (Decimal(2) * u).exp()
    e05u = (Decimal("0.5") * u).exp()
    x = PI * e2u
    s = Decimal(0)
    for m in range(1, 16):
        xm = x * Decimal(m * m)
        if xm > Decimal(180):
            break
        s += (Decimal(4) * xm * xm - Decimal(6) * xm) * (-xm).exp()
    return Decimal(2) * e05u * s


def build_simpson_nodes(B_str="2.8", N=280):
    B = Decimal(B_str)
    h = B / Decimal(2 * N)
    nodes = []
    for i in range(2 * N + 1):
        u = h * Decimal(i)
        w = Decimal(1) if (i == 0 or i == 2 * N) else (Decimal(4) if i % 2 == 1 else Decimal(2))
        nodes.append((u, w * (h / Decimal(3))))
    return nodes


NODES = build_simpson_nodes("2.8", 280)


def xi_unit_disk_taylor(D=25, M=65):
    fact = [Decimal(1)]
    for k in range(1, 2 * M + 4):
        fact.append(fact[-1] * k)
    gammas = []
    xi_wts = [(u, wt * phi_xi_dec(u)) for u, wt in NODES]
    for k in range(M + 1):
        s = sum(w * (Decimal(1) if k == 0 else u ** (2 * k)) for u, w in xi_wts)
        gammas.append(DC(s / fact[2 * k], 0))

    z_ser = [DC("0.5", 0)] + [DC(1, 0)] * D
    z2_ser = poly_mul_dc(z_ser, z_ser, D)
    H_ser = [DC(0, 0)] * (D + 1)
    z2_pow = [DC(1, 0)] + [DC(0, 0)] * D
    for k in range(M + 1):
        ck = gammas[k]
        for j in range(D + 1):
            H_ser[j] = H_ser[j] + ck * z2_pow[j]
        z2_pow = poly_mul_dc(z2_pow, z2_ser, D)
    return H_ser


def theta_char_val(N: int, chi_fn, is_even: bool, t: Decimal) -> DC:
    sr = Decimal(0)
    si = Decimal(0)
    c = PI * t / Decimal(N)
    n = 1
    while True:
        arg = c * Decimal(n * n)
        if arg > Decimal(180):
            break
        e = (-arg).exp()
        cr, ci = chi_fn(n)
        wt = Decimal(1) if is_even else Decimal(n)
        sr += Decimal(2) * cr * wt * e
        si += Decimal(2) * ci * wt * e
        n += 1
    return DC(sr, si)


def gauss_root_number(N: int, chi_fn, is_even: bool) -> DC:
    tau_re = Decimal(0)
    tau_im = Decimal(0)
    for a in range(1, N):
        cr, ci = chi_fn(a)
        if cr == 0 and ci == 0:
            continue
        c, s = dec_cos_sin(TWO_PI * Decimal(a) / Decimal(N))
        tau_re += cr * c - ci * s
        tau_im += cr * s + ci * c
    sqN = Decimal(N).sqrt()
    if is_even:
        return DC(tau_re / sqN, tau_im / sqN)
    else:
        return DC(tau_im / sqN, -tau_re / sqN)


def char_unit_disk_taylor(N: int, chi_fn, is_even: bool, D=25, M_z=110):
    """
    generalCharAbsorber N chi (1/2 + z) = sum_{m>=0} (gamma_tilde_m / m!) * z^m
    where z = (1 + u) / (2 * (1 - u)) = 1/2 + u + u^2 + ...
    """
    eps = gauss_root_number(N, chi_fn, is_even)
    a_shift = Decimal("0.5") if is_even else Decimal("1.5")

    fact = [Decimal(1)]
    for k in range(1, M_z + 4):
        fact.append(fact[-1] * k)

    # Precompute integrand weights on NODES
    integrand_nodes = []
    for u, wt in NODES:
        t = (Decimal(2) * u).exp()
        scale = (a_shift * u).exp() * wt
        th = theta_char_val(N, chi_fn, is_even, t)
        th_bar = th.conj()
        pos_part = th + eps * th_bar
        neg_part = th - eps * th_bar
        integrand_nodes.append((u, DC(scale, 0) * pos_part, DC(scale, 0) * neg_part))

    coeffs_z = []
    for m in range(M_z + 1):
        even_m = (m % 2 == 0)
        tot = DC(0, 0)
        for u, pos_p, neg_p in integrand_nodes:
            upow = Decimal(1) if m == 0 else u ** m
            tot = tot + DC(upow, 0) * (pos_p if even_m else neg_p)
        coeffs_z.append(tot / DC(fact[m], 0))

    z_ser = [DC("0.5", 0)] + [DC(1, 0)] * D
    H_ser = [DC(0, 0)] * (D + 1)
    z_pow = [DC(1, 0)] + [DC(0, 0)] * D
    for m in range(M_z + 1):
        cm = coeffs_z[m]
        for j in range(D + 1):
            H_ser[j] = H_ser[j] + cm * z_pow[j]
        if m < M_z:
            z_pow = poly_mul_dc(z_pow, z_ser, D)
    return H_ser, eps


# ---------------------------------------------------------------------------
# Part 1: #085 Cayley Reciprocity & Off-Line Quartet Li-Keiper Divergence
# ---------------------------------------------------------------------------
def run_part_1(xi_c):
    reciprocity_checks = []
    test_points = [
        ("crit_14.1347", Decimal("0.5"), Decimal("14.134725141734693790457251983562")),
        ("crit_50.0", Decimal("0.5"), Decimal("50.0")),
        ("off_0.6_14.1347", Decimal("0.6"), Decimal("14.1347")),
        ("off_0.6_50.0", Decimal("0.6"), Decimal("50.0")),
        ("off_0.75_14.1347", Decimal("0.75"), Decimal("14.1347")),
        ("off_0.75_50.0", Decimal("0.75"), Decimal("50.0")),
        ("off_0.75_1.0", Decimal("0.75"), Decimal("1.0")),
        ("siegel_0.75_0.0", Decimal("0.75"), Decimal("0.0")),
    ]
    for label, sig, gam in test_points:
        s = DC(sig, gam)
        u_s = mobius_u(s)
        u_1ms = mobius_u(DC(1) - s)
        w_s = mobius_w(s)
        prod_err = (u_s * u_1ms - DC(1)).abs()
        inv_err = (u_1ms - DC(1) / u_s).abs()
        neg_err = (u_s + w_s).abs()
        ns_def_s = (u_s.norm_sq() - Decimal(1)) - (Decimal(1) - Decimal(2) * sig) / s.norm_sq()
        ns_def_1ms = (u_1ms.norm_sq() - Decimal(1)) - (Decimal(2) * sig - Decimal(1)) / (DC(1) - s).norm_sq()
        reciprocity_checks.append({
            "label": label,
            "sigma": float(sig),
            "gamma": float(gam),
            "abs_u_s": f"{u_s.abs():.18f}",
            "abs_u_1ms": f"{u_1ms.abs():.18f}",
            "prod_u_err": float(prod_err),
            "inv_u_err": float(inv_err),
            "u_plus_w_err": float(neg_err),
            "normSq_defect_s_err": float(abs(ns_def_s)),
            "normSq_defect_1ms_err": float(abs(ns_def_1ms)),
        })

    # Critical-line boundedness sanity check (n = 1..60)
    crit_line_checks = []
    for gam_str in ["14.134725141734693790457251983562", "50.0"]:
        s = DC("0.5", Decimal(gam_str))
        u_s = mobius_u(s)
        vals = []
        max_im = Decimal(0)
        for n in range(1, 61):
            un = u_s.pow_nat(n)
            pair = (DC(1) - un) + (DC(1) - un.conj())
            max_im = max(max_im, abs(pair.im))
            vals.append(float(pair.re))
        crit_line_checks.append({
            "gamma": float(gam_str),
            "abs_u_minus_1": float(abs(u_s.abs() - Decimal(1))),
            "min_pair_n1_60": min(vals),
            "max_pair_n1_60": max(vals),
            "max_imag_part": float(max_im),
            "always_in_0_4": all(-1e-50 <= v <= 4.0 + 1e-50 for v in vals),
        })

    # Off-line quartet divergence grid: primary {0.6, 0.75} x {14.1347, 50.0} + low-height contrast
    quartet_grid = [
        ("primary_0.6_14.1347", Decimal("0.6"), Decimal("14.1347")),
        ("primary_0.6_50.0", Decimal("0.6"), Decimal("50.0")),
        ("primary_0.75_14.1347", Decimal("0.75"), Decimal("14.1347")),
        ("primary_0.75_50.0", Decimal("0.75"), Decimal("50.0")),
        ("low_0.6_1.0", Decimal("0.6"), Decimal("1.0")),
        ("low_0.75_1.0", Decimal("0.75"), Decimal("1.0")),
        ("low_0.75_0.5", Decimal("0.75"), Decimal("0.5")),
        ("siegel_0.75_0.0", Decimal("0.75"), Decimal("0.0")),
    ]
    gamma_E = 0.5772156649015329
    quartet_results = []
    for label, sig, gam in quartet_grid:
        rho = DC(sig, gam)
        u_rho = mobius_u(rho)
        u_1mrho = mobius_u(DC(1) - rho)
        r = u_rho.abs()
        R = u_1mrho.abs()
        theta = dec_atan2(u_1mrho.im, u_1mrho.re)

        n0_norm_60 = None
        n0_ext_norm_60 = None
        n0_neg_60 = None
        max_root_60 = 0.0
        min_q_60 = float("inf")
        max_q_60 = float("-inf")
        samples_60 = {}
        max_im_err = Decimal(0)

        for n in range(1, 61):
            ur_n = u_rho.pow_nat(n)
            u1_n = u_1mrho.pow_nat(n)
            int_pair_re = (DC(1) - ur_n).re + (DC(1) - ur_n.conj()).re
            ext_pair_re = (DC(1) - u1_n).re + (DC(1) - u1_n.conj()).re
            full_c = (DC(1) - ur_n) + (DC(1) - ur_n.conj()) + (DC(1) - u1_n) + (DC(1) - u1_n.conj())
            max_im_err = max(max_im_err, abs(full_c.im))
            q_val = float(int_pair_re + ext_pair_re)
            ext_val = float(ext_pair_re)
            root_q = abs(q_val) ** (1.0 / n) if q_val != 0 else 0.0
            root_ext = abs(ext_val) ** (1.0 / n) if ext_val != 0 else 0.0
            if n0_norm_60 is None and root_q > 1.0:
                n0_norm_60 = n
            if n0_ext_norm_60 is None and root_ext > 1.0:
                n0_ext_norm_60 = n
            if n0_neg_60 is None and q_val < 0.0:
                n0_neg_60 = n
            max_root_60 = max(max_root_60, root_q)
            min_q_60 = min(min_q_60, q_val)
            max_q_60 = max(max_q_60, q_val)
            if n in (1, 2, 5, 10, 20, 30, 44, 60):
                samples_60[str(n)] = {
                    "ext_pair": round(ext_val, 8),
                    "int_pair": round(float(int_pair_re), 8),
                    "quartet": round(q_val, 8),
                    "root_abs_q": round(root_q, 8),
                }

        # Extended scan to locate first negative quartet value and asymptotic xi crossover
        n0_neg_exact = n0_neg_60
        q_at_n0_neg = None
        if n0_neg_exact is not None:
            u1_n = u_1mrho.pow_nat(n0_neg_exact)
            ur_n = u_rho.pow_nat(n0_neg_exact)
            q_at_n0_neg = float((DC(1) - ur_n).re + (DC(1) - ur_n.conj()).re + (DC(1) - u1_n).re + (DC(1) - u1_n.conj()).re)

        R_f = float(R)
        r_f = float(r)
        if n0_neg_exact is None:
            log_R = math.log(R_f)
            for n in range(1, 2000):
                cos_nt = math.cos(n * theta)
                if n * log_R < 500:
                    q_f = 4.0 - 2.0 * (r_f ** n + R_f ** n) * cos_nt
                    if q_f < 0.0:
                        n0_neg_exact = n
                        q_at_n0_neg = q_f
                        break
                elif cos_nt > 0:
                    n0_neg_exact = n
                    q_at_n0_neg = None
                    break

        # Perturbed xi crossover: exact on n = 1..len(xi_c) using xi_c, plus asymptotic scan up to 300000
        exact_pert_neg_le_21 = None
        if label == "low_0.75_1.0":
            for n in range(1, len(xi_c) + 1):
                ur_n = u_rho.pow_nat(n)
                u1_n = u_1mrho.pow_nat(n)
                q_d = (DC(1) - ur_n).re + (DC(1) - ur_n.conj()).re + (DC(1) - u1_n).re + (DC(1) - u1_n.conj()).re
                tot_d = xi_c[n - 1].re + q_d
                if exact_pert_neg_le_21 is None and tot_d < 0:
                    exact_pert_neg_le_21 = {"n": n, "lambda_xi": float(xi_c[n - 1].re), "quartet": float(q_d), "total": float(tot_d)}

        n_cross_xi = None
        val_cross_xi = None
        for n in range(15, 600000):
            cos_nt = math.cos(n * theta)
            if cos_nt <= 0:
                continue
            # Use log to avoid float overflow at huge n
            # 2 * R^n * cos(nt) > (n/2) * (log n + gamma_E - 1 - log(2*pi))
            lhs_log = math.log(2.0 * cos_nt) + n * math.log(R_f)
            lam_est = 0.5 * n * (math.log(n) + gamma_E - 1.0 - math.log(2.0 * math.pi))
            if lhs_log > math.log(max(lam_est + 4.0, 1e-12)):
                n_cross_xi = n
                val_cross_xi = round(lam_est - (math.exp(lhs_log) - 4.0), 4) if lhs_log < 50 else "-exp_blowup"
                break

        # Pigeonhole sector witness: for N0 in {100, 1000, 5000}, find n in [N0, 6*N0] with cos(n*theta) >= 0.5
        pigeonhole_witnesses = []
        for N0 in (100, 1000, 5000):
            # Step by multiples k * N0, k = 1..6 (guaranteed by 6-box Pigeonhole!)
            best = None
            for k in range(1, 7):
                n_w = k * N0
                c_w = math.cos(n_w * theta)
                if c_w >= 0.5:
                    log_abs_q = math.log(max(abs(2.0 * c_w * (R_f ** n_w) if n_w * math.log(R_f) < 500 else 1.0), 1e-30))
                    # Exact n-th root via log(|q|)/n
                    if n_w * math.log(R_f) < 500:
                        q_w = 4.0 - 2.0 * (r_f ** n_w + R_f ** n_w) * c_w
                        root_w = abs(q_w) ** (1.0 / n_w)
                        q_str = f"{q_w:.6e}"
                    else:
                        log_q = math.log(2.0 * c_w) + n_w * math.log(R_f)
                        root_w = math.exp(log_q / n_w)
                        q_str = f"-exp({log_q:.2f})"
                    best = {
                        "N0": N0,
                        "witness_n": n_w,
                        "k_mult": k,
                        "cos_n_theta": round(c_w, 6),
                        "quartet_val": q_str,
                        "abs_q_1_over_n": round(root_w, 8),
                    }
                    break
            pigeonhole_witnesses.append(best)

        quartet_results.append({
            "label": label,
            "sigma": float(sig),
            "gamma": float(gam),
            "r_abs_u_rho": round(r_f, 10),
            "R_abs_u_1mrho": round(R_f, 10),
            "theta_rad": round(theta, 8),
            "full_period_2pi_over_abs_theta": round(2.0 * math.pi / abs(theta), 2) if theta != 0 else None,
            "n0_norm_gt_1_in_1_60": n0_norm_60,
            "n0_ext_norm_gt_1_in_1_60": n0_ext_norm_60,
            "n0_neg_in_1_60": n0_neg_60,
            "min_quartet_in_1_60": round(min_q_60, 8),
            "max_quartet_in_1_60": round(max_q_60, 8),
            "max_root_in_1_60": round(max_root_60, 8),
            "first_neg_quartet_n0": n0_neg_exact,
            "quartet_at_first_neg_n0": round(q_at_n0_neg, 8) if q_at_n0_neg is not None else None,
            "exact_xi_pert_neg_le_21": exact_pert_neg_le_21,
            "asymptotic_xi_pert_crossover_n": n_cross_xi,
            "asymptotic_xi_pert_at_crossover": val_cross_xi,
            "max_imag_err": float(max_im_err),
            "samples_1_to_60": samples_60,
            "pigeonhole_sector_witnesses": pigeonhole_witnesses,
        })

    return {
        "cayley_reciprocity_checks": reciprocity_checks,
        "critical_line_pair_checks": crit_line_checks,
        "offline_quartet_divergence": quartet_results,
    }


# ---------------------------------------------------------------------------
# Part 2: Finite Langlands Product Additivity across Cyclotomic Fields Q(zeta_m)
# ---------------------------------------------------------------------------
def build_cyclotomic_characters(m: int):
    """
    Explicit exact character specs (chi_fn, conductor, is_even, is_real, name) for m in {3, 4, 5, 8, 12}.
    """
    def chi1(_n):
        return (Decimal(1), Decimal(0))

    def chi3_odd(n):
        r = n % 3
        if r == 0:
            return (Decimal(0), Decimal(0))
        return (Decimal(1), Decimal(0)) if r == 1 else (Decimal(-1), Decimal(0))

    def chi4_odd(n):
        r = n % 4
        if r == 1:
            return (Decimal(1), Decimal(0))
        if r == 3:
            return (Decimal(-1), Decimal(0))
        return (Decimal(0), Decimal(0))

    def chi5_even(n):
        r = n % 5
        if r == 0:
            return (Decimal(0), Decimal(0))
        return (Decimal(1), Decimal(0)) if r in (1, 4) else (Decimal(-1), Decimal(0))

    def chi5_ord4(n):
        r = n % 5
        if r == 0:
            return (Decimal(0), Decimal(0))
        if r == 1:
            return (Decimal(1), Decimal(0))
        if r == 2:
            return (Decimal(0), Decimal(1))
        if r == 3:
            return (Decimal(0), Decimal(-1))
        return (Decimal(-1), Decimal(0))

    def chi5_ord4_bar(n):
        re, im = chi5_ord4(n)
        return (re, -im)

    def chi8_even(n):
        r = n % 8
        if r in (1, 7):
            return (Decimal(1), Decimal(0))
        if r in (3, 5):
            return (Decimal(-1), Decimal(0))
        return (Decimal(0), Decimal(0))

    def chi8_odd(n):
        r = n % 8
        if r in (1, 3):
            return (Decimal(1), Decimal(0))
        if r in (5, 7):
            return (Decimal(-1), Decimal(0))
        return (Decimal(0), Decimal(0))

    def chi12_even(n):
        r = n % 12
        if r in (1, 11):
            return (Decimal(1), Decimal(0))
        if r in (5, 7):
            return (Decimal(-1), Decimal(0))
        return (Decimal(0), Decimal(0))

    def imprimitive_wrap(base_fn, mod_m):
        return lambda n: (Decimal(0), Decimal(0)) if math.gcd(n, mod_m) != 1 else base_fn(n)

    specs = {
        3: [
            {"id": "1", "cond": 1, "even": True, "real": True, "prim_fn": chi1, "imprim_fn": imprimitive_wrap(chi1, 3)},
            {"id": "chi_{-3}", "cond": 3, "even": False, "real": True, "prim_fn": chi3_odd, "imprim_fn": chi3_odd},
        ],
        4: [
            {"id": "1", "cond": 1, "even": True, "real": True, "prim_fn": chi1, "imprim_fn": imprimitive_wrap(chi1, 4)},
            {"id": "chi_{-4}", "cond": 4, "even": False, "real": True, "prim_fn": chi4_odd, "imprim_fn": chi4_odd},
        ],
        5: [
            {"id": "1", "cond": 1, "even": True, "real": True, "prim_fn": chi1, "imprim_fn": imprimitive_wrap(chi1, 5)},
            {"id": "chi_{+5}", "cond": 5, "even": True, "real": True, "prim_fn": chi5_even, "imprim_fn": chi5_even},
            {"id": "chi_{5,ord4}", "cond": 5, "even": False, "real": False, "prim_fn": chi5_ord4, "imprim_fn": chi5_ord4},
            {"id": "conj(chi_{5,ord4})", "cond": 5, "even": False, "real": False, "prim_fn": chi5_ord4_bar, "imprim_fn": chi5_ord4_bar},
        ],
        8: [
            {"id": "1", "cond": 1, "even": True, "real": True, "prim_fn": chi1, "imprim_fn": imprimitive_wrap(chi1, 8)},
            {"id": "chi_{-4}", "cond": 4, "even": False, "real": True, "prim_fn": chi4_odd, "imprim_fn": imprimitive_wrap(chi4_odd, 8)},
            {"id": "chi_{+8}", "cond": 8, "even": True, "real": True, "prim_fn": chi8_even, "imprim_fn": chi8_even},
            {"id": "chi_{-8}", "cond": 8, "even": False, "real": True, "prim_fn": chi8_odd, "imprim_fn": chi8_odd},
        ],
        12: [
            {"id": "1", "cond": 1, "even": True, "real": True, "prim_fn": chi1, "imprim_fn": imprimitive_wrap(chi1, 12)},
            {"id": "chi_{-3}", "cond": 3, "even": False, "real": True, "prim_fn": chi3_odd, "imprim_fn": imprimitive_wrap(chi3_odd, 12)},
            {"id": "chi_{-4}", "cond": 4, "even": False, "real": True, "prim_fn": chi4_odd, "imprim_fn": imprimitive_wrap(chi4_odd, 12)},
            {"id": "chi_{+12}", "cond": 12, "even": True, "real": True, "prim_fn": chi12_even, "imprim_fn": chi12_even},
        ],
    }
    return specs[m]


def euler_phi(n: int) -> int:
    res = n
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            res -= res // p
        p += 1
    if x > 1:
        res -= res // x
    return res


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0:
            return False
    return True


def run_part_2():
    D = 22
    # Build primitive Taylor series once
    xi_H = xi_unit_disk_taylor(D=D, M=65)
    xi_c = log_deriv_series(xi_H, D - 1)  # 0..20

    prim_cache = {"1": (xi_H, xi_c, DC(1, 0))}
    char_defs = {}
    for m in (3, 4, 5, 8, 12):
        for spec in build_cyclotomic_characters(m):
            char_defs[spec["id"]] = spec

    for cid, spec in char_defs.items():
        if cid == "1":
            continue
        H_c, eps = char_unit_disk_taylor(spec["cond"], spec["prim_fn"], spec["even"], D=D, M_z=115)
        c_c = log_deriv_series(H_c, D - 1)
        prim_cache[cid] = (H_c, c_c, eps)

    # Check non-real pair cancellation on chi_{5,ord4} vs conj(chi_{5,ord4})
    c_ord4 = prim_cache["chi_{5,ord4}"][1]
    c_ord4_bar = prim_cache["conj(chi_{5,ord4})"][1]
    max_ord4_im = max(float(abs(v.im)) for v in c_ord4)
    max_conj_match_err = max(float((c_ord4_bar[n] - c_ord4[n].conj()).abs()) for n in range(len(c_ord4)))
    max_pair_im_err = max(float(abs((c_ord4[n] + c_ord4_bar[n]).im)) for n in range(len(c_ord4)))

    # Verify Gaussian Weil prime-power sum additivity + cyclotomic fields
    primes = [p for p in range(2, 200) if is_prime(p)]
    alpha_w = 0.25
    t0_w = 14.1347251417

    cyclotomic_reports = []
    for m in (3, 4, 5, 8, 12):
        specs = build_cyclotomic_characters(m)
        phi_m = euler_phi(m)
        assert len(specs) == phi_m

        # 1. Exact prime-power weight identity sum chi*(p^k) == phi(m_p) * [p^k === 1 (mod m_p)]
        prime_pow_mismatches = 0
        ramified_imprim_discrepancies = []
        weil_sum_by_char = [0.0 + 0.0j for _ in specs]
        weil_sum_total_direct = 0.0 + 0.0j
        max_prime_weight_im = 0.0

        for p in primes:
            m_p = m
            while m_p % p == 0:
                m_p //= p
            phi_mp = euler_phi(m_p)
            log_p = math.log(p)
            pk = p
            k = 1
            while pk <= 2000:
                expected_w = float(phi_mp) if (pk % m_p == 1 or m_p == 1) else 0.0
                sum_prim = DC(0, 0)
                sum_imprim = DC(0, 0)
                for idx, sp in enumerate(specs):
                    cr, ci = sp["prim_fn"](pk)
                    sum_prim = sum_prim + DC(cr, ci)
                    ir, ii = sp["imprim_fn"](pk)
                    sum_imprim = sum_imprim + DC(ir, ii)
                    # Gaussian Weil test weight g_hat(log pk) = sqrt(pi/alpha) * exp(-((log pk)^2)/(4*alpha)) * cos(t0 * log pk) / sqrt(pk)
                    u_pk = k * log_p
                    g_val = math.sqrt(math.pi / alpha_w) * math.exp(-(u_pk ** 2) / (4.0 * alpha_w)) * math.cos(t0_w * u_pk) / math.sqrt(pk)
                    term_w = complex(float(cr), float(ci)) * log_p * g_val
                    weil_sum_by_char[idx] += term_w
                max_prime_weight_im = max(max_prime_weight_im, float(abs(sum_prim.im)))
                if abs(float(sum_prim.re) - expected_w) > 1e-12 or abs(float(sum_prim.im)) > 1e-12:
                    prime_pow_mismatches += 1
                if m % p == 0 and abs(float(sum_prim.re) - float(sum_imprim.re)) > 1e-9:
                    if len(ramified_imprim_discrepancies) < 6:
                        ramified_imprim_discrepancies.append({
                            "p": p,
                            "k": k,
                            "p_pow_k": pk,
                            "sum_primitive_chi_star": float(sum_prim.re),
                            "sum_imprimitive_chi": float(sum_imprim.re),
                        })
                u_pk = k * log_p
                g_val = math.sqrt(math.pi / alpha_w) * math.exp(-(u_pk ** 2) / (4.0 * alpha_w)) * math.cos(t0_w * u_pk) / math.sqrt(pk)
                weil_sum_total_direct += expected_w * log_p * g_val
                pk *= p
                k += 1

        weil_sum_of_chars = sum(weil_sum_by_char)
        weil_additivity_err = abs(weil_sum_of_chars - weil_sum_total_direct)

        # 2. Exact 60-digit Unit-Disk Power-Series Product & liLogDerivCoeff Additivity
        H_prod = [DC(1, 0)] + [DC(0, 0)] * D
        c_sum_expected = [DC(0, 0)] * (D - 1)
        for sp in specs:
            H_f, c_f, _ = prim_cache[sp["id"]]
            H_prod = poly_mul_dc(H_prod, H_f, D)
            for n in range(D - 1):
                c_sum_expected[n] = c_sum_expected[n] + c_f[n]

        c_prod = log_deriv_series(H_prod, D - 1)
        max_li_add_err = max(float((c_prod[n] - c_sum_expected[n]).abs()) for n in range(D - 1))
        max_li_im = max(float(abs(c_prod[n].im)) for n in range(D - 1))
        all_li_positive = all(c_prod[n].re > 0 for n in range(D - 1))

        cyclotomic_reports.append({
            "m": m,
            "phi_m": phi_m,
            "factors": [{"id": sp["id"], "conductor": sp["cond"], "even": sp["even"], "real": sp["real"], "imprimitive_mod_m": sp["cond"] < m} for sp in specs],
            "prime_power_weight_mismatches_p_le_200": prime_pow_mismatches,
            "max_prime_weight_imag": max_prime_weight_im,
            "ramified_imprimitive_discrepancies": ramified_imprim_discrepancies,
            "weil_sum_total_real": round(weil_sum_total_direct.real, 12),
            "weil_sum_total_imag": float(abs(weil_sum_total_direct.imag)),
            "weil_additivity_err": float(weil_additivity_err),
            "li_additivity_max_err_n0_20": float(max_li_add_err),
            "li_product_max_imag_n0_20": float(max_li_im),
            "li_all_positive_lambda_1_to_21": all_li_positive,
            "lambda_1": float(c_prod[0].re),
            "lambda_5": float(c_prod[4].re),
            "lambda_10": float(c_prod[9].re),
            "lambda_21": float(c_prod[20].re),
        })

    # 3. Non-real pair cancellation on actual first zeros of xi, chi4, and chi5_ord4
    # Locate first zero of xi and chi4 on Re(s) = 1/2, plus first zero of chi5_ord4 via Dirichlet L-function
    # Precompute node weights once for fast bisection
    xi_nodes = [(u, wt * phi_xi_dec(u)) for u, wt in NODES]

    def eval_xi_real_t(t_val):
        tot = Decimal(0)
        for u, w in xi_nodes:
            c, _ = dec_cos_sin(t_val * u)
            tot += w * c
        return tot

    def bisect_real(fn, a0, b0, steps=65):
        a, b = Decimal(str(a0)), Decimal(str(b0))
        fa = fn(a)
        for _ in range(steps):
            mid = (a + b) / 2
            fm = fn(mid)
            if fa * fm <= 0:
                b = mid
            else:
                a, fa = mid, fm
        return (a + b) / 2

    gamma1_xi = bisect_real(eval_xi_real_t, 14.0, 14.3)
    # Check chi4 zero near t = 6.0209
    def phi_chi4_dec(u: Decimal) -> Decimal:
        e2u = (Decimal(2) * u).exp()
        e15u = (Decimal("1.5") * u).exp()
        x = (PI / Decimal(4)) * e2u
        s = Decimal(0)
        for k in range(1, 28, 2):
            c = 1 if (k % 4 == 1) else -1
            xk2 = x * Decimal(k * k)
            if xk2 > Decimal(180):
                break
            s += Decimal(c * k) * (-xk2).exp()
        return Decimal(2) * e15u * s

    chi4_nodes = [(u, wt * phi_chi4_dec(u)) for u, wt in NODES]

    def eval_chi4_real_t(t_val):
        tot = Decimal(0)
        for u, w in chi4_nodes:
            c, _ = dec_cos_sin(t_val * u)
            tot += w * c
        return tot

    gamma1_chi4 = bisect_real(eval_chi4_real_t, 5.9, 6.2)

    # First critical-line zero of chi5_ord4 (near t ~ 6.1836, asymmetric: note t < 0 has zero near -4.13!)
    chi5_spec = char_defs["chi_{5,ord4}"]
    eps_chi5 = prim_cache["chi_{5,ord4}"][2]
    chi5_nodes = []
    for u, wt in NODES:
        t = (Decimal(2) * u).exp()
        scale = (Decimal("1.5") * u).exp() * wt
        th = theta_char_val(5, chi5_spec["prim_fn"], False, t)
        chi5_nodes.append((u, DC(scale, 0) * th, DC(scale, 0) * (eps_chi5 * th.conj())))

    def eval_chi5_abs_t(t_val):
        tot = DC(0, 0)
        for u, w1, w2 in chi5_nodes:
            c, s = dec_cos_sin(t_val * u)
            e_pos = DC(c, s)
            e_neg = DC(c, -s)
            tot = tot + w1 * e_pos + w2 * e_neg
        return tot

    # Note: generalCharAbsorber(5, chi5_ord4, 1/2 + i*t) = sqrt(eps) * Z_real(t)!
    # Divide by sqrt(eps) so it is purely real on Re(s) = 1/2!
    eps_ang = math.atan2(float(eps_chi5.im), float(eps_chi5.re))
    c_half, s_half = dec_cos_sin(Decimal(str(-0.5 * eps_ang)))
    inv_sqrt_eps = DC(c_half, s_half)
    # Refine inv_sqrt_eps^2 == eps^{-1} with 2 Newton steps in 60-digit Decimal!
    inv_eps = DC(1, 0) / eps_chi5
    for _ in range(4):
        inv_sqrt_eps = DC("0.5", 0) * (inv_sqrt_eps + inv_eps / inv_sqrt_eps)

    def eval_chi5_hardy_Z(t_val):
        val = eval_chi5_abs_t(t_val) * inv_sqrt_eps
        return val.re

    gamma1_chi5_pos = bisect_real(eval_chi5_hardy_Z, 5.5, 6.8)
    gamma1_chi5_neg = bisect_real(eval_chi5_hardy_Z, -5.0, -3.5)
    z_pos_res = eval_chi5_abs_t(gamma1_chi5_pos).abs()
    z_neg_res = eval_chi5_abs_t(gamma1_chi5_neg).abs()

    actual_zero_pair_checks = []
    for zname, gam_v in [("xi_gamma1", gamma1_xi), ("chi4_gamma1", gamma1_chi4), ("chi5_ord4_pos_gamma1", gamma1_chi5_pos), ("chi5_ord4_neg_gamma1", gamma1_chi5_neg)]:
        rho = DC("0.5", gam_v)
        u = mobius_u(rho)
        pair_vals = []
        max_im = Decimal(0)
        for n in range(1, 21):
            un = u.pow_nat(n)
            pair = (DC(1) - un) + (DC(1) - un.conj())
            max_im = max(max_im, abs(pair.im))
            pair_vals.append(float(pair.re))
        actual_zero_pair_checks.append({
            "name": zname,
            "gamma": f"{gam_v:.18f}",
            "abs_u_minus_1": float(abs(u.abs() - Decimal(1))),
            "pair_n1": round(pair_vals[0], 10),
            "pair_n10": round(pair_vals[9], 10),
            "pair_n20": round(pair_vals[19], 10),
            "max_pair_imag": float(max_im),
            "all_in_0_4": all(-1e-50 <= v <= 4.0 + 1e-50 for v in pair_vals),
        })

    return {
        "primitive_absorber_self_tests": {
            "xi_H0_err": float(abs(xi_H[0].re - Decimal("0.5"))),
            "chi5_ord4_root_number_abs_err": float(abs(prim_cache["chi_{5,ord4}"][2].abs() - Decimal(1))),
            "chi5_ord4_individual_max_imag_li": max_ord4_im,
            "chi5_ord4_conj_match_err": max_conj_match_err,
            "chi5_ord4_pair_cancel_max_imag_err": max_pair_im_err,
        },
        "cyclotomic_fields": cyclotomic_reports,
        "actual_zero_pair_cancellation": {
            "chi5_ord4_pos_zero_residual": float(z_pos_res),
            "chi5_ord4_neg_zero_residual": float(z_neg_res),
            "asymmetry_confirmed": float(abs(gamma1_chi5_pos + gamma1_chi5_neg)) > 1.0,
            "zero_pairs": actual_zero_pair_checks,
        },
    }, xi_c


def main():
    t0 = time.time()
    part2, xi_c = run_part_2()
    part1 = run_part_1(xi_c)
    elapsed = time.time() - t0

    q_075_14 = next(r for r in part1["offline_quartet_divergence"] if r["label"] == "primary_0.75_14.1347")
    q_06_50 = next(r for r in part1["offline_quartet_divergence"] if r["label"] == "primary_0.6_50.0")
    z_pos = next(z for z in part2["actual_zero_pair_cancellation"]["zero_pairs"] if z["name"] == "chi5_ord4_pos_gamma1")
    z_neg = next(z for z in part2["actual_zero_pair_cancellation"]["zero_pairs"] if z["name"] == "chi5_ord4_neg_gamma1")

    guardrails = [
        {
            "id": "RH-GUARD-20a",
            "title": "Quartet Phase-Lag Oscillation vs. Upper-Envelope limsup = |u(1-rho)| > 1",
            "detail": (
                "For an off-line quartet (rho, 1-rho, conj(rho), 1-conj(rho)) with rho = sigma + i*gamma (sigma > 1/2), "
                "|u(1-rho)| = 1/|u(rho)| > 1, but the quartet Li term q_n = 4 - 2*(r^n + R^n)*cos(n*theta) is NOT "
                "monotone and NOT eventually negative for all n >= n_0: whenever cos(n*theta) <= 0 we have q_n >= 4 > 0. "
                "Moreover, at critical heights gamma in {14.1347, 50.0}, the small phase angle theta ~ -1/gamma keeps "
                "q_n > 0 on ALL of n = 1..60 (first turning negative at n_0 = 88..89 for gamma=14.1347 and n_0 = 313..314 "
                "for gamma=50.0), while |q_n|^(1/n) > 1 already occurs inside 1..60 (n = 11 and n = 37). When added to "
                "lambda_n(xi) ~ (n/2) log n, positivity masks the blowup until 2*R^n*cos(n*theta) > (n/2) log n "
                f"(asymptotic crossover n = {q_075_14['asymptotic_xi_pert_crossover_n']} at (0.75, 14.1347) and "
                f"n = {q_06_50['asymptotic_xi_pert_crossover_n']} at (0.6, 50.0)). Lean 4.36 refutation must therefore target "
                "Cauchy-Hadamard limsup = |u(1-rho)| > 1 and the Pigeonhole sector subsequence n in [N_0, 6*N_0] where cos(n*theta) >= 1/2."
            ),
        },
        {
            "id": "RH-GUARD-20b",
            "title": "Primitive chi* vs. Imprimitive chi in Cyclotomic Product Factorization",
            "detail": (
                "For composite cyclotomic conductors such as m = 8 and m = 12, zeta_{Q(zeta_m)}(s) = prod_{chi mod m} L(s, chi*) "
                "MUST use induced primitive characters chi* (chi.primitiveCharacter) rather than imprimitive chi mod m. "
                "At ramified primes p | m (e.g., p=2, 3 for m=12), imprimitive characters vanish identically whereas chi* "
                "restores the exact cyclotomic prime-ideal factors (e.g., chi_{-3}*(2) = -1 giving (1 - 4^{-s})^{-1} at p=2 "
                "and chi_{-4}*(3) = -1 giving (1 - 9^{-s})^{-1} at p=3)."
            ),
        },
        {
            "id": "RH-GUARD-20c",
            "title": "Non-Real Character Li Asymmetry vs. Conjugate-Pair Cancellation",
            "detail": (
                "A single non-real primitive character (e.g. chi_{5,ord4} mod 5, m=5) has asymmetric critical-line zeros "
                f"(gamma_1^+ = {float(z_pos['gamma']):.6f} vs. gamma_1^- = {float(z_neg['gamma']):.6f}) and strictly complex "
                f"liLogDerivCoeff values (max |Im| = {part2['primitive_absorber_self_tests']['chi5_ord4_individual_max_imag_li']:.6f}), "
                "so positivity fails to even be well-typed on a single non-real factor; pairing {chi, conj(chi)} inside "
                "the cyclotomic product cancels imaginary parts identically via (1 - u^n) + (1 - conj(u)^n) = 2*Re(1 - u^n)."
            ),
        },
    ]

    out = {
        "probe": "probe_grh29_r2_cayley_li_and_cyclotomic",
        "lane": "R2 (GRH29) Phase 1",
        "elapsed_seconds": round(elapsed, 3),
        "precision_digits": getcontext().prec,
        "part1_cayley_quartet_divergence": part1,
        "part2_cyclotomic_langlands_additivity": part2,
        "guardrails": guardrails,
    }

    out_path = Path(
        "/home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/grh_stage10_research/probe_grh29_r2_cayley_li_and_cyclotomic.json"
    )
    txt = json.dumps(out, indent=2)
    out_path.write_text(txt)
    print(f"Wrote {out_path} ({len(txt)} bytes) in {elapsed:.2f}s")


if __name__ == "__main__":
    main()
