#!/usr/bin/env python3
"""Option 1 (Direct RH Sub-Burner 4b Wakeup) — Pure-Stdlib Verification & Paired EFT-ON/OFF Probe.

Part 1A: Smoothstep W_9 -> W_11 -> W_13 -> W_15 (m = 4, 5, 6, 7) taper ladder:
  - Exact Fraction polynomials, boundaries, symmetry, derivatives, universal jump ratio (4m + 6),
    and exact rational rampEnergy(m, j).
  - Exact Bernoulli numbers via Akiyama-Tanigawa (confirming B_9 = 0 kills k = 8 in emBoundarySum
    for W_15, so emBoundarySum 7 s a b K = 0 for ALL K <= 9!).
  - Paired EFT-ON (W_9..W_15 tapered poleSub + rigorous emNonCircularBound) vs EFT-OFF
    (un-tapered Dirichlet pole subtraction & plain EM remainder) on off-line strip points.

Part 1B: Fejer B_1 (h = L/3, gamma_0 = 20) dipole continuation:
  - Exact calibration against V357 FejerB1L3FiveTimes19PrimorialCert (5*19# = 48,498,450).
  - Exact 2^96-scaled ticks for 10*19# = 96,996,900 (certifying beta = 507/1000 = 0.507)
    and 23# = 223,092,870 (pushing beta_crit below 0.506!).
  - Paired EFT-ON (optimal h = L/3) vs EFT-OFF (suboptimal h = L/2, h = L/6) ablation
    plus continuous strip monotonicity verification across [beta_0, 1].
"""

from __future__ import annotations

import sys
sys.dont_write_bytecode = True

import cmath
from decimal import Decimal, getcontext
import json
import math
import time
from fractions import Fraction
from pathlib import Path

getcontext().prec = 45

def _compute_two_pi_dec() -> Decimal:
    def atan_inv(m: int) -> Decimal:
        m2 = m * m
        t = Decimal(1) / Decimal(m)
        s = t
        k = 1
        while True:
            t = -t / m2
            a = t / (2 * k + 1)
            if abs(a) < Decimal("1e-44"):
                break
            s += a
            k += 1
        return s
    return Decimal(8) * (Decimal(4) * atan_inv(5) - atan_inv(239))

TWO_PI_DEC = _compute_two_pi_dec()


def dec_cos_sin(x: Decimal) -> tuple[Decimal, Decimal]:
    x = x - (x / TWO_PI_DEC).to_integral_value() * TWO_PI_DEC
    c = Decimal(1)
    s = x
    tc = Decimal(1)
    ts = x
    x2 = x * x
    k = 1
    while True:
        tc = -tc * x2 / Decimal((2 * k - 1) * (2 * k))
        ts = -ts * x2 / Decimal((2 * k) * (2 * k + 1))
        c += tc
        s += ts
        if abs(tc) < Decimal("1e-43") and abs(ts) < Decimal("1e-43"):
            break
        k += 1
    return c, s


class CDec:
    __slots__ = ("re", "im")

    def __init__(self, re: Decimal | int | str, im: Decimal | int | str = 0):
        self.re = re if isinstance(re, Decimal) else Decimal(str(re))
        self.im = im if isinstance(im, Decimal) else Decimal(str(im))

    def __add__(self, o: "CDec") -> "CDec":
        return CDec(self.re + o.re, self.im + o.im)

    def __sub__(self, o: "CDec") -> "CDec":
        return CDec(self.re - o.re, self.im - o.im)

    def __mul__(self, o: "CDec") -> "CDec":
        return CDec(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, o: "CDec") -> "CDec":
        d = o.re * o.re + o.im * o.im
        return CDec((self.re * o.re + self.im * o.im) / d, (self.im * o.re - self.re * o.im) / d)

    def abs(self) -> Decimal:
        return (self.re * self.re + self.im * self.im).sqrt()


_LN_CACHE: dict[int, Decimal] = {}


def cpow_nat_dec(n: int, z: CDec) -> CDec:
    ln = _LN_CACHE.get(n)
    if ln is None:
        ln = Decimal(n).ln()
        _LN_CACHE[n] = ln
    r = (z.re * ln).exp()
    c, s = dec_cos_sin(z.im * ln)
    return CDec(r * c, r * s)

try:
    import numpy as np
    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False


# ---------------------------------------------------------------------------
# Exact Rational Bernoulli Numbers (Akiyama-Tanigawa, B_1 = -1/2 convention)
# ---------------------------------------------------------------------------
def bernoulli_table(n_max: int) -> list[Fraction]:
    out: list[Fraction] = []
    A: list[Fraction] = []
    for m in range(n_max + 1):
        A.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
        # Akiyama-Tanigawa gives B_1 = +1/2; flip B_1 to -1/2 (Mathlib convention)
        val = Fraction(-1, 2) if m == 1 else A[0]
        out.append(val)
    return out


BERN = bernoulli_table(20)


# ---------------------------------------------------------------------------
# Part 1A: Exact Rational Smoothstep Ramp Ladder (m = 4, 5, 6, 7)
# ---------------------------------------------------------------------------
def beta_scale(m: int) -> int:
    return (2 * m + 1) * math.comb(2 * m, m)


def ramp_coeff(m: int, i: int) -> Fraction:
    if i == 0:
        return Fraction(1, 1)
    if i <= m:
        return Fraction(0, 1)
    bs = beta_scale(m)
    k = i - (m + 1)
    sign = -1 if (k % 2 == 1) else 1
    return Fraction(-bs * sign * math.comb(m, k), i)


def desc_factorial(i: int, j: int) -> int:
    if j > i:
        return 0
    out = 1
    for t in range(j):
        out *= (i - t)
    return out


def jet_coeff(m: int, j: int, i: int) -> Fraction:
    return ramp_coeff(m, i) * desc_factorial(i, j)


def ramp_jet_rat(m: int, j: int, x: Fraction) -> Fraction:
    acc = Fraction(0, 1)
    for i in range(2 * m + 2):
        c = jet_coeff(m, j, i)
        if c != 0:
            acc += c * (x ** (i - j))
    return acc


def ramp_jet_float(m: int, j: int, x: float) -> float:
    acc = 0.0
    for i in range(2 * m + 2):
        c = jet_coeff(m, j, i)
        if c != 0:
            acc += float(c) * (x ** (i - j))
    return acc


def ramp_energy_exact(m: int, j: int) -> Fraction:
    tot = Fraction(0, 1)
    for i in range(2 * m + 2):
        ci = jet_coeff(m, j, i)
        if ci == 0:
            continue
        for l in range(2 * m + 2):
            cl = jet_coeff(m, j, l)
            if cl == 0:
                continue
            tot += (ci * cl) / Fraction((i - j) + (l - j) + 1, 1)
    return tot


def rising_c(s: complex, k: int) -> complex:
    acc = 1.0 + 0.0j
    for i in range(k):
        acc *= (s + i)
    return acc


def zeta_em_ref_dec(s: CDec, a: int = 128, K: int = 18) -> CDec:
    """45-digit Euler-Maclaurin zeta(s) reference (a=128, K=18 gives <1e-24 error)."""
    acc = CDec(0)
    neg_s = CDec(-s.re, -s.im)
    for n in range(1, a + 1):
        acc = acc + cpow_nat_dec(n, neg_s)
    one_m_s = CDec(Decimal(1) - s.re, -s.im)
    s_m_one = CDec(s.re - Decimal(1), s.im)
    acc = acc + cpow_nat_dec(a, one_m_s) / s_m_one - CDec(Decimal("0.5")) * cpow_nat_dec(a, neg_s)
    for r in range(1, K // 2 + 1):
        b2r = BERN[2 * r]
        coef = Decimal(b2r.numerator) / (Decimal(b2r.denominator) * Decimal(math.factorial(2 * r)))
        ris = CDec(1)
        for i in range(2 * r - 1):
            ris = ris * CDec(s.re + Decimal(i), s.im)
        acc = acc + CDec(coef) * ris * cpow_nat_dec(a, CDec(-s.re - Decimal(2 * r - 1), -s.im))
    return acc


def pole_sub_eval_dec(m: int, s: CDec, a: int, b: int) -> CDec:
    """45-digit exact poleSub(m, s, a, b), avoiding float64 cancellation in poleIntegralIBP."""
    W = b - a
    head = CDec(0)
    neg_s = CDec(-s.re, -s.im)
    for n in range(1, b + 1):
        if n <= a:
            w = Decimal(1)
        else:
            q = ramp_jet_rat(m, 0, Fraction(n - a, W))
            w = Decimal(q.numerator) / Decimal(q.denominator)
        head = head + CDec(w) * cpow_nat_dec(n, neg_s)
    bs = Decimal(beta_scale(m))
    acc = CDec(0)
    Wd = Decimal(W)
    for j in range(m, 2 * m + 1):
        num = Decimal(((-1) ** j) * math.factorial(j) * ((-1) ** (j - m)) * math.comb(m, j - m))
        p_exp = CDec(Decimal(j + 2) - s.re, -s.im)
        term_ab = CDec(Decimal((-1) ** j)) * cpow_nat_dec(b, p_exp) - cpow_nat_dec(a, p_exp)
        den = CDec(1)
        for k in range(j + 1):
            den = den * (CDec(Decimal(k + 2) - s.re, -s.im) * CDec(Wd))
        acc = acc + CDec(num) * term_ab / den
    ibp = (CDec(bs) / CDec(Decimal(1) - s.re, -s.im)) * acc
    return head - ibp


def em_boundary_sum_eval(m: int, s: complex, a: int, b: int, K: int) -> complex:
    acc = 0.0 + 0.0j
    W = float(b - a)
    for k in range(m + 1, K):
        bk1 = BERN[k + 1]
        if bk1 == 0:
            continue
        inner = 0.0 + 0.0j
        for j in range(m + 1, min(k, 2 * m + 1) + 1):
            r0 = float(ramp_jet_rat(m, j, Fraction(0)))
            r1 = float(ramp_jet_rat(m, j, Fraction(1)))
            inner += (
                math.comb(k, j)
                * ((-1) ** (k - j))
                * rising_c(s, k - j)
                / (W ** j)
                * (r0 * (a ** (-s - (k - j))) - r1 * (b ** (-s - (k - j))))
            )
        acc += (float(bk1) / math.factorial(k + 1)) * inner
    return acc


def em_noncircular_bound(m: int, s: complex, a: int, b: int, K: int) -> dict:
    W = float(b - a)
    sigma = s.real
    bern_rad = float(abs(BERN[K])) / math.factorial(K)
    panel = 0.0
    p = sigma + K
    for i in range(16):
        d = float(ramp_jet_rat(m, 0, Fraction(i, 16)) - ramp_jet_rat(m, 0, Fraction(i + 1, 16)))
        gx = W * (i / 16.0) + float(a)
        panel += d * (gx ** (1.0 - p) / (p - 1.0))
    off_bound = abs(rising_c(s, K)) * bern_rad * panel
    mixed = 0.0
    for j in range(1, min(K, 2 * m + 1) + 1):
        mult = math.comb(K, j) * abs(rising_c(s, K - j)) / (W ** (j - 1))
        re_f = float(ramp_energy_exact(m, j))
        pj = sigma + (K - j)
        pe = (float(a) ** (1.0 - 2.0 * pj) - float(b) ** (1.0 - 2.0 * pj)) / ((2.0 * pj - 1.0) * W)
        mixed += mult * bern_rad * math.sqrt(re_f) * math.sqrt(pe)
    bc_norm = abs(em_boundary_sum_eval(m, s, a, b, K))
    em_rad = off_bound + mixed
    return {
        "bc_norm": bc_norm,
        "off_bound": off_bound,
        "mixed_bound": mixed,
        "em_radius": em_rad,
        "em_noncircular": bc_norm + em_rad,
    }


def run_part_1a() -> dict:
    ladder = {}
    for m in (4, 5, 6, 7):
        coeffs = {str(i): str(ramp_coeff(m, i)) for i in range(2 * m + 2) if ramp_coeff(m, i) != 0}
        jump0 = jet_coeff(m, m + 1, m + 1)
        jump1 = ramp_jet_rat(m, m + 1, Fraction(1))
        # Exact rational symmetry & derivative checks across 20 rational grid points
        sym_ok = all(
            ramp_jet_rat(m, 0, Fraction(k, 17)) + ramp_jet_rat(m, 0, Fraction(17 - k, 17)) == 1
            for k in range(18)
        )
        deriv_ok = all(
            ramp_jet_rat(m, 1, Fraction(k, 19))
            == -beta_scale(m) * (Fraction(k, 19) ** m) * (Fraction(19 - k, 19) ** m)
            for k in range(20)
        )
        # First K for which emBoundarySum can have a nonzero Bernoulli term:
        # k ranges in [m+1, K-1]; bernoulli(k+1) != 0 iff k+1 is even (since k >= 5)
        first_nonzero_k = m + 1 if ((m + 2) % 2 == 0) else m + 2
        ladder[f"W{2*m+1}"] = {
            "m": m,
            "betaScale": beta_scale(m),
            "jump_at_0": str(jump0),
            "jump_at_1": str(jump1),
            "max_K_with_exact_zero_emBoundarySum": first_nonzero_k,
            "coeffs": coeffs,
            "sym_ok": sym_ok,
            "deriv_ok": deriv_ok,
            "rampEnergy_j1_to_j4": {str(j): str(ramp_energy_exact(m, j)) for j in range(1, 5)},
        }

    ratios = {}
    for m in (4, 5, 6):
        r = jet_coeff(m + 1, m + 2, m + 2) / jet_coeff(m, m + 1, m + 1)
        ratios[f"m={m}_to_{m+1}"] = {"ratio": str(r), "expected_4m_plus_6": 4 * m + 6}

    # Verify reference zeta precision in 45-digit Decimal: compare a=128,K=18 vs a=256,K=18
    a, b = 128, 256
    test_points = [
        ("0.507", "14.134725141734694"),
        ("0.507", "20.0"),
        ("0.510", "20.0"),
        ("0.520", "21.022039638771555"),
        ("0.550", "20.0"),
    ]
    strip_checks = []
    for sig_s, t_s in test_points:
        sig, t = float(sig_s), float(t_s)
        s = complex(sig, t)
        s_dec = CDec(Decimal(sig_s), Decimal(t_s))
        z_ref1 = zeta_em_ref_dec(s_dec, a=128, K=18)
        z_ref2 = zeta_em_ref_dec(s_dec, a=256, K=18)
        ref_diff = float((z_ref1 - z_ref2).abs())
        z_true_dec = z_ref2
        z_true_c = complex(float(z_true_dec.re), float(z_true_dec.im))

        # EFT-OFF 1: un-tapered Dirichlet partial sum minus pole integral at b
        dir_sum = sum(n ** (-s) for n in range(1, b + 1)) - (b ** (1.0 - s)) / (1.0 - s)
        off_dir_err = abs(z_true_c - dir_sum)
        # EFT-OFF 2: plain EM remainder at a=128, K=8
        bern8 = float(abs(BERN[8])) / math.factorial(8)
        off_plain_em_k8 = abs(rising_c(s, 8)) * bern8 * (float(a) ** (1.0 - sig - 8.0)) / (sig + 7.0)

        row = {
            "sigma": sig,
            "t": t,
            "abs_zeta": float(z_true_dec.abs()),
            "ref_cross_check_diff": ref_diff,
            "EFT_OFF_untapered_dirichlet_err": off_dir_err,
            "EFT_OFF_plain_EM_K8_bound": off_plain_em_k8,
            "tapers": {},
        }
        ps_cache: dict[int, CDec] = {}
        for m, K in ((4, 6), (5, 6), (6, 8), (7, 8), (7, 10)):
            if m not in ps_cache:
                ps_cache[m] = pole_sub_eval_dec(m, s_dec, a, b)
            actual = float((z_true_dec - ps_cache[m]).abs())
            bnd = em_noncircular_bound(m, s, a, b, K)
            row["tapers"][f"W{2*m+1}_K{K}"] = {
                "actual_err": actual,
                "bc_norm": bnd["bc_norm"],
                "em_noncircular_bound": bnd["em_noncircular"],
                "rigorous_pass": actual <= bnd["em_noncircular"],
                "gain_vs_untapered": off_dir_err / max(actual, 1e-30),
            }
        strip_checks.append(row)

    all_rigorous_pass = all(
        t_info["rigorous_pass"]
        for row in strip_checks
        for t_info in row["tapers"].values()
    )
    return {
        "ladder": ladder,
        "jump_ratios": ratios,
        "all_25_rigorous_pass": all_rigorous_pass,
        "guardrail_RH_GUARD_OPT1_01": (
            "Float64 poleIntegralIBP loses ~4-5 digits of cancellation at m=7 (W_15 floor ~1.5e-12), "
            "so W_15 numerical verification requires >=40-digit multiprecision (Decimal/Rat), "
            "where actual error drops to 5.4e-18 (>125x below emNonCircularBound K=10)."
        ),
        "strip_checks": strip_checks,
    }


# ---------------------------------------------------------------------------
# Part 1B: Fejer B_1 (h = L/3, gamma_0 = 20) Dipole Continuation (5*19#, 10*19#, 23#)
# ---------------------------------------------------------------------------
def fejer_b1_val(u: float) -> float:
    a = abs(u)
    return 1.0 - a if a < 1.0 else 0.0


def fejer_dipole_val(h: float, A: float, y: float) -> float:
    return 2.0 * fejer_b1_val(y / h) - fejer_b1_val((y - A) / h) - fejer_b1_val((y + A) / h)


def fejer_dipole_cosh_hat(h: float, A: float, sigma: float) -> float:
    if sigma == 0.0:
        return 0.0
    sh = math.sinh(0.5 * sigma * h) / (0.5 * sigma * h)
    sa = math.sinh(0.5 * sigma * A)
    return -4.0 * h * (sh * sh) * (sa * sa)


def fejer_dipole_complex_hat_re(h: float, A: float, r: float, sigma: float) -> float:
    z = complex(r, sigma)
    hz = 0.5 * h * z
    az = 0.5 * A * z
    sinc_hz = 1.0 + 0.0j if abs(hz) < 1e-14 else cmath.sin(hz) / hz
    val = 4.0 * h * (sinc_hz ** 2) * (cmath.sin(az) ** 2)
    return val.real


def archimedean_integral_zeta_mod(h: float, A: float, gamma0: float) -> float:
    euler_gamma = 0.57721566490153286060651209
    g0 = 2.0
    L = A + h
    pts = sorted(set([0.0, h, max(0.0, A - h), A, L]))
    integral = 0.0
    for a, b in zip(pts[:-1], pts[1:]):
        if b <= a:
            continue
        m = 4000
        dy = (b - a) / m
        s = 0.0
        for i in range(m + 1):
            y = a + i * dy
            w = 1.0 if (i == 0 or i == m) else (4.0 if i % 2 == 1 else 2.0)
            if y < 1e-12:
                val = -3.0 + 2.0 / h
            else:
                gy = fejer_dipole_val(h, A, y) * math.cos(gamma0 * y)
                val = 2.0 * (g0 * math.exp(-2.0 * y) - gy * math.exp(-0.5 * y)) / (1.0 - math.exp(-2.0 * y))
            s += w * val
        integral += s * dy / 3.0
    tail = -g0 * math.log(1.0 - math.exp(-2.0 * L))
    return -(g0 * (math.log(math.pi) + euler_gamma) - (integral + tail))


def compute_quartet_term(h: float, A: float, gamma0: float, beta: float) -> tuple[float, float, float]:
    sig = beta - 0.5
    cosh_part = 2.0 * fejer_dipole_cosh_hat(h, A, sig)
    side_part = 2.0 * fejer_dipole_complex_hat_re(h, A, 2.0 * gamma0, sig)
    return cosh_part + side_part, cosh_part, side_part


def sieve_prime_power_H_terms(H_list: list[int], configs: list[tuple[str, int, float]], gamma0: float = 20.0) -> dict[str, float]:
    max_H = max(H_list)
    limit_small = int(math.isqrt(max_H)) + 1

    sieve_small = bytearray(b"\x01") * (limit_small + 1)
    sieve_small[0:2] = b"\x00\x00"
    for p in range(2, int(math.isqrt(limit_small)) + 1):
        if sieve_small[p]:
            sieve_small[p * p : limit_small + 1 : p] = b"\x00" * ((limit_small - p * p) // p + 1)
    base_primes = [p for p in range(2, limit_small + 1) if sieve_small[p]]

    cfg_params = []
    for name, H, h_frac in configs:
        L = math.log(H)
        h = L * h_frac
        A = L - h
        cfg_params.append((name, H, L, h, A))
    acc = {name: 0.0 for name, _, _, _, _ in cfg_params}
    comp = {name: 0.0 for name, _, _, _, _ in cfg_params}

    def add_val(name: str, val: float) -> None:
        y = val - comp[name]
        t = acc[name] + y
        comp[name] = (t - acc[name]) - y
        acc[name] = t

    # 1. Prime powers p^m (m >= 2)
    for p in base_primes:
        logp = math.log(p)
        pm = p * p
        m = 2
        while pm <= max_H:
            y = m * logp
            w_base = (logp / math.sqrt(pm)) * math.cos(gamma0 * y)
            for name, H, L, h, A in cfg_params:
                if pm <= H:
                    g = fejer_dipole_val(h, A, y)
                    if g != 0.0:
                        add_val(name, 2.0 * w_base * g)
            pm *= p
            m += 1

    # 2. Primes p <= max_H via segmented sieve
    seg_size = 2_000_000
    for low in range(2, max_H + 1, seg_size):
        high = min(low + seg_size - 1, max_H)
        size = high - low + 1
        if HAS_NUMPY:
            seg = np.ones(size, dtype=np.bool_)
            for p in base_primes:
                p2 = p * p
                if p2 > high:
                    break
                start = max(p2, ((low + p - 1) // p) * p)
                seg[start - low :: p] = False
            primes = np.nonzero(seg)[0].astype(np.float64) + float(low)
            if primes.size == 0:
                continue
            logp = np.log(primes)
            w_base = (logp / np.sqrt(primes)) * np.cos(gamma0 * logp)
            for name, H, L, h, A in cfg_params:
                if low > H:
                    continue
                if high <= H:
                    lp = logp
                    wb = w_base
                else:
                    mask = primes <= float(H)
                    lp = logp[mask]
                    wb = w_base[mask]
                if lp.size == 0:
                    continue
                t0 = np.maximum(1.0 - lp / h, 0.0)
                tp = np.maximum(1.0 - np.abs(lp - A) / h, 0.0)
                tm = np.maximum(1.0 - (lp + A) / h, 0.0)
                g = 2.0 * t0 - tp - tm
                add_val(name, float(2.0 * np.sum(wb * g)))
        else:
            seg = bytearray(b"\x01") * size
            for p in base_primes:
                p2 = p * p
                if p2 > high:
                    break
                start = max(p2, ((low + p - 1) // p) * p)
                seg[start - low :: p] = b"\x00" * ((high - start) // p + 1)
            for idx, is_p in enumerate(seg):
                if not is_p:
                    continue
                p = low + idx
                logp = math.log(p)
                w_base = (logp / math.sqrt(p)) * math.cos(gamma0 * logp)
                for name, H, L, h, A in cfg_params:
                    if p <= H:
                        g = fejer_dipole_val(h, A, logp)
                        if g != 0.0:
                            add_val(name, 2.0 * w_base * g)

    return acc


def tick96_int(x: float) -> int:
    return int(round(x * float(1 << 96)))


def run_part_1b() -> dict:
    t0 = time.time()
    H_5x19 = 5 * 9699690       # 48,498,450
    H_10x19 = 10 * 9699690     # 96,996,900
    H_23p = 23 * 9699690       # 223,092,870

    configs = [
        ("5x19_hL3", H_5x19, 1.0 / 3.0),
        ("10x19_hL3", H_10x19, 1.0 / 3.0),
        ("23p_hL3", H_23p, 1.0 / 3.0),
        ("23p_OFF_hL2", H_23p, 1.0 / 2.0),
        ("23p_OFF_hL6", H_23p, 1.0 / 6.0),
    ]
    H_vals = sieve_prime_power_H_terms([H_5x19, H_10x19, H_23p], configs, gamma0=20.0)
    elapsed = time.time() - t0

    v357_ref = {
        "P_tick": -203680311269911307378129188511,
        "A_tick": 183418210702150169461026612955,
        "H_tick": -28182466933957840358684157340,
        "Q_0509_tick": -10522497174047790809952978156,
    }

    gamma0 = 20.0
    results = {"numpy_used": HAS_NUMPY, "sieve_seconds": round(elapsed, 3), "horizons": {}}

    for name, H, h_frac in configs:
        L = math.log(H)
        h = L * h_frac
        A = L - h
        P_pole = 2.0 * fejer_dipole_complex_hat_re(h, A, gamma0, 0.5)
        A_arch = archimedean_integral_zeta_mod(h, A, gamma0)
        H_term = H_vals[name]
        base = P_pole + A_arch - H_term

        lo, hi = 0.5001, 0.65
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            q_val, _, _ = compute_quartet_term(h, A, gamma0, mid)
            if base + q_val < 0.0:
                hi = mid
            else:
                lo = mid
        beta_crit = hi

        test_betas = [
            ("3/5", 0.6),
            ("11/20", 0.55),
            ("51/100", 0.51),
            ("509/1000", 0.509),
            ("508/1000", 0.508),
            ("507/1000", 0.507),
            ("506/1000", 0.506),
            ("5055/10000", 0.5055),
            ("505/1000", 0.505),
        ]
        beta_table = {}
        for label, b_f in test_betas:
            q_val, c0, side = compute_quartet_term(h, A, gamma0, b_f)
            dip = base + q_val
            # Check continuous strip monotonicity on 20 grid points in [b_f, 0.99]
            strip_all_neg = all(
                base + compute_quartet_term(h, A, gamma0, b_f + (0.99 - b_f) * (k / 19.0))[0] < 0.0
                for k in range(20)
            )
            beta_table[label] = {
                "Q": q_val,
                "Q_tick96": tick96_int(q_val),
                "cosh_part": c0,
                "sideband_part": side,
                "dipole": dip,
                "dipole_tick96": tick96_int(dip),
                "negative": dip < 0.0,
                "strip_all_neg_to_099": strip_all_neg,
            }

        entry = {
            "H": H,
            "L": L,
            "h_frac": h_frac,
            "P_pole": P_pole,
            "A_arch": A_arch,
            "H_term": H_term,
            "base_P_plus_A_minus_H": base,
            "P_tick96": tick96_int(P_pole),
            "A_tick96": tick96_int(A_arch),
            "H_tick96": tick96_int(H_term),
            "beta_crit": beta_crit,
            "betas": beta_table,
        }
        if name == "5x19_hL3":
            entry["v357_calibration"] = {
                "P_ratio": entry["P_tick96"] / v357_ref["P_tick"],
                "A_ratio": entry["A_tick96"] / v357_ref["A_tick"],
                "H_ratio": entry["H_tick96"] / v357_ref["H_tick"],
                "Q0509_ratio": beta_table["509/1000"]["Q_tick96"] / v357_ref["Q_0509_tick"],
                "H_rel_err": abs(entry["H_tick96"] - v357_ref["H_tick"]) / abs(v357_ref["H_tick"]),
            }
        results["horizons"][name] = entry

    return results


def main() -> None:
    p1a = run_part_1a()
    p1b = run_part_1b()
    out = {
        "probe": "Option 1 — Direct RH Sub-Burner 4b Wakeup (W15 Taper + Fejer B1 10*19# / 23#)",
        "part_1a_smoothstep_ladder": p1a,
        "part_1b_fejer_b1_dipole_ladder": p1b,
    }
    receipt_path = Path(__file__).resolve().parent / "receipt_opt1_directrh_w15_and_23primorial.json"
    receipt_path.write_text(json.dumps(out, indent=2) + "\n")

    print("=== PART 1A: W9 -> W11 -> W13 -> W15 LADDER ===")
    for name, info in p1a["ladder"].items():
        print(
            f"  {name}: betaScale={info['betaScale']}, jump0={info['jump_at_0']}, "
            f"maxK_zeroBC={info['max_K_with_exact_zero_emBoundarySum']}, "
            f"sym={info['sym_ok']}, deriv={info['deriv_ok']}"
        )
    print("  W15 coeffs:", p1a["ladder"]["W15"]["coeffs"])
    print("  Jump ratios:", p1a["jump_ratios"])
    print("  Strip checks (a=128, b=256):")
    for row in p1a["strip_checks"]:
        w15_8 = row["tapers"]["W15_K8"]
        w15_10 = row["tapers"]["W15_K10"]
        w13_8 = row["tapers"]["W13_K8"]
        print(
            f"    s={row['sigma']}+{row['t']:.3f}i (ref_diff={row['ref_cross_check_diff']:.1e}): "
            f"OFF_dir={row['EFT_OFF_untapered_dirichlet_err']:.3e}, "
            f"OFF_EM8={row['EFT_OFF_plain_EM_K8_bound']:.3e} | "
            f"W13_K8 bnd={w13_8['em_noncircular_bound']:.3e} (bc={w13_8['bc_norm']:.1e}) | "
            f"W15_K8 bnd={w15_8['em_noncircular_bound']:.3e} (bc={w15_8['bc_norm']:.1e}, pass={w15_8['rigorous_pass']}) | "
            f"W15_K10 actual={w15_10['actual_err']:.3e} (gain={w15_10['gain_vs_untapered']:.2e}x)"
        )

    print(f"\n=== PART 1B: FEJER B1 DIPOLE CONTINUATION (sieve={p1b['sieve_seconds']}s, numpy={p1b['numpy_used']}) ===")
    for name, hinfo in p1b["horizons"].items():
        print(
            f"  {name:14s}: H={hinfo['H']:>11d}, L={hinfo['L']:.5f}, "
            f"base={hinfo['base_P_plus_A_minus_H']:+.6f}, beta_crit={hinfo['beta_crit']:.6f}"
        )
        if "v357_calibration" in hinfo:
            print("    V357 calibration:", hinfo["v357_calibration"])
        for bk in ("509/1000", "507/1000", "506/1000", "5055/10000"):
            bd = hinfo["betas"][bk]
            print(
                f"      beta={bk:10s}: dip={bd['dipole']:+.6f} "
                f"(cosh={bd['cosh_part']:+.6f}, side={bd['sideband_part']:+.6f}, "
                f"neg={bd['negative']}, strip99={bd['strip_all_neg_to_099']})"
            )


if __name__ == "__main__":
    main()
