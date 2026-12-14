#!/usr/bin/env python3
"""
Tachikoma Mission `P5-RH-MABS-SAWTOOTH-SURVEY-2` (`v3.46A` — Direct RH Overdue Burner):
Non-Circular `c_min(delta)` Scaling, Higher-Order `#159` Outward Smoothsteps (`w5 -> w7 -> w9`),
100% `zeta`-Free Phase-Guided Cut Selection & `GEM-04` Sawtooth, and Compact-Support
Fejer `B_1 (sinc^2)` Off-Line Dipole Hybrid.

Strict Isolation & `NFF-LAW-2c` / `0xFF-01` Hygiene Contract:
  - Writes ONLY inside `ExactFlickerTheorem/research/v3_46A_DirectRH_NonCircular_Saddle_Survey2_Lab/`.
  - Compiles C++17 native `#016 bPulse` + `#171 extendBankLead` kernel strictly in
    `/tmp/v346a_directrh_noncirc_survey2/`.
  - ZERO edits to `.lean`, `Tracking/`, or master Crystals; ZERO `lake`/`git` calls.
  - ZERO external zero tables (critical zeros recomputed natively via Hardy-Z sign-change
    counting + bisection), ZERO probabilistic primality tests, ZERO JSON floats (every
    non-integer numeric value stored as an exact reduced integer `[num, den]` pair),
    `sys.dont_write_bytecode = True`, deterministic byte-identical replay (`sort_keys=True`).
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import cmath
from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
import json
import math
from pathlib import Path
import subprocess
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
LAB_DIR = REPO_ROOT / "research" / "v3_46A_DirectRH_NonCircular_Saddle_Survey2_Lab"
RECEIPT_PATH = LAB_DIR / "receipt_v3_46A.json"
V342A_RECEIPT_PATH = (
    REPO_ROOT
    / "research"
    / "v3_42A_DirectRH_Mabs_Sawtooth_Survey1_Lab"
    / "receipt_rh_mabs_sawtooth_v342a.json"
)
SCRATCH_DIR = Path("/tmp/v346a_directrh_noncirc_survey2")

# Six deltas spanning [0.001, 0.10] (exact subset of v3.42A sigmas!)
SIGMAS: Tuple[Tuple[str, float, Fraction], ...] = (
    ("0.501", 0.501, Fraction(1, 1000)),
    ("0.505", 0.505, Fraction(5, 1000)),
    ("0.51", 0.51, Fraction(1, 100)),
    ("0.52", 0.52, Fraction(2, 100)),
    ("0.55", 0.55, Fraction(5, 100)),
    ("0.60", 0.60, Fraction(1, 10)),
)
TRACK4_DELTAS: Tuple[Tuple[str, Fraction], ...] = (
    ("0.001", Fraction(1, 1000)),
    ("0.005", Fraction(5, 1000)),
    ("0.01", Fraction(1, 100)),
    ("0.02", Fraction(2, 100)),
    ("0.05", Fraction(5, 100)),
    ("0.10", Fraction(1, 10)),
    ("0.15", Fraction(3, 20)),
    ("0.20", Fraction(1, 5)),
)
TRACK4_PRIMORIALS: Tuple[int, ...] = (210, 2310, 30030, 510510)
TAPERS: Tuple[str, ...] = ("w5", "w7", "w9")
RINGS: Tuple[str, ...] = ("ring_148", "mu_ring")

TWO_PI = 2.0 * math.pi
LOG_PI = math.log(math.pi)
HALF_LOG_2PI = 0.5 * math.log(TWO_PI)
PI_QUARTER = 0.25 * math.pi
EULER_GAMMA = 0.577215664901532860606512090082402431
WEIL_OFFSET = EULER_GAMMA + LOG_PI

STIRLING_COEFFS: Tuple[float, ...] = (
    1.0 / 12.0,
    -1.0 / 360.0,
    1.0 / 1260.0,
    -1.0 / 1680.0,
    1.0 / 1188.0,
    -691.0 / 360360.0,
    1.0 / 156.0,
)

# 8-point Gauss-Legendre nodes & weights on [-1, 1]
GL8_X: Tuple[float, ...] = (
    -0.96028985649753623168,
    -0.79666647741362673959,
    -0.52553240991632898582,
    -0.18343464249564980494,
    0.18343464249564980494,
    0.52553240991632898582,
    0.79666647741362673959,
    0.96028985649753623168,
)
GL8_W: Tuple[float, ...] = (
    0.10122853629037625915,
    0.22238103445337447054,
    0.31370664587788728734,
    0.36268378337836198297,
    0.36268378337836198297,
    0.31370664587788728734,
    0.22238103445337447054,
    0.10122853629037625915,
)


# ---------------------------------------------------------------------------
# 0. Exact Rational `[num, den]` Serialization & Strict Zero-Float Guards
# ---------------------------------------------------------------------------


def qpair(f: Fraction) -> List[int]:
    return [f.numerator, f.denominator]


def dec_to_qpair(
    x: Decimal, sig_digits: int = 10, min_places: int = 8, max_places: int = 24
) -> List[int]:
    """Convert Decimal to an exact reduced integer `[num, den]` pair (zero floats)."""
    if not x.is_finite():
        raise ValueError(f"Non-finite Decimal value: {x}")
    if x == 0:
        return [0, 1]
    ax = abs(x)
    exp10 = ax.adjusted()
    places = max(min_places, sig_digits - 1 - exp10)
    if places > max_places:
        places = max_places
    if places < 0:
        places = 0
    scale = 10 ** places
    with localcontext() as ctx:
        ctx.prec = max(64, abs(exp10) + places + 20)
        scaled = int((x * Decimal(scale)).to_integral_value(rounding="ROUND_HALF_EVEN"))
    f = Fraction(scaled, scale)
    return [f.numerator, f.denominator]


def tok_to_qpair(
    tok: str, sig_digits: int = 10, min_places: int = 8, max_places: int = 24
) -> List[int]:
    return dec_to_qpair(Decimal(tok), sig_digits=sig_digits, min_places=min_places, max_places=max_places)


def float_to_qpair(
    x: float, sig_digits: int = 10, min_places: int = 8, max_places: int = 24
) -> List[int]:
    if not math.isfinite(x):
        raise ValueError(f"Non-finite value: {x}")
    return dec_to_qpair(Decimal(f"{x:.15e}"), sig_digits=sig_digits, min_places=min_places, max_places=max_places)


def qp_to_float(pair: Sequence[int]) -> float:
    return pair[0] / pair[1]


def assert_no_floats(obj: Any, path: str = "$") -> None:
    if isinstance(obj, float):
        raise TypeError(f"Forbidden raw JSON float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            assert_no_floats(v, f"{path}[{idx}]")


def reject_float(s: str) -> Any:
    raise ValueError(f"Forbidden JSON float/constant encountered: {s!r}")


class OpCounter:
    def __init__(self) -> None:
        self.counts: Dict[str, int] = {}

    def inc(self, key: str, delta: int = 1) -> None:
        self.counts[key] = self.counts.get(key, 0) + int(delta)

    def as_sorted_positive(self) -> Dict[str, int]:
        return {k: v for k, v in sorted(self.counts.items()) if v > 0}


# ---------------------------------------------------------------------------
# 1. Native EFT `#016 bPulse` + `#171 extendBankLead` Prime Generator (Python)
# ---------------------------------------------------------------------------


def bpulse(q: int, base: int, slot: int) -> int:
    """Exact `#016 bPulse` integer-division pulse."""
    x = base + slot
    return x // q - (x - 1) // q


def extend_bank_lead(top: int, ops: OpCounter) -> Tuple[int, ...]:
    """Native `#016 bPulse` frozen head + `#171 extendBankLead` quotient-shear wave."""
    m_head = math.isqrt(top) + 1
    m = 2
    head: List[int] = [2]
    while m < m_head:
        t = min(m * m, m_head)
        lead = tuple(q for q in head if q * q <= t)
        for x in range(m + 1, t + 1):
            unhit = True
            for q in lead:
                if q * q > x:
                    break
                ops.inc("bpulse_016_head_evals")
                if bpulse(q, m, x - m):
                    unhit = False
                    break
            if unhit:
                head.append(x)
        m = t
    if top <= m_head:
        out = tuple(p for p in head if p <= top)
        ops.inc("extendBankLead_171_primes", len(out))
        return out
    wave_hit = bytearray(top + 1)
    for q in head:
        start = q * q
        if start <= m_head:
            start = ((m_head // q) + 1) * q
        for x in range(start, top + 1, q):
            wave_hit[x] = 1
    bank = head + [x for x in range(m_head + 1, top + 1) if not wave_hit[x]]
    ops.inc("extendBankLead_171_primes", len(bank))
    return tuple(bank)


# ---------------------------------------------------------------------------
# 2. Native Zero-Table Riemann Zeta & Hardy-Z Critical Zero Locator
# ---------------------------------------------------------------------------


def _bernoulli_even_q(max_k: int) -> List[Fraction]:
    n_max = 2 * max_k
    a_tbl: List[Fraction] = []
    out: List[Fraction] = []
    for m in range(n_max + 1):
        a_tbl.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            a_tbl[j - 1] = j * (a_tbl[j - 1] - a_tbl[j])
        if m >= 2 and (m % 2 == 0):
            out.append(a_tbl[0])
    return out


_LOG_CACHE: List[float] = [0.0] + [math.log(n) for n in range(1, 4097)]


def _get_log_int(n: int) -> float:
    cur = len(_LOG_CACHE)
    if n >= cur:
        for k in range(cur, n + 1):
            _LOG_CACHE.append(math.log(float(k)))
    return _LOG_CACHE[n]


def log_gamma_complex(z: complex) -> complex:
    log_acc = 0.0j
    cur = z
    while cur.real < 12.0:
        log_acc += cmath.log(cur)
        cur += 1.0
    inv_z = 1.0 / cur
    inv_z2 = inv_z * inv_z
    poly = 0.0j
    p = inv_z
    for coeff in STIRLING_COEFFS:
        poly += coeff * p
        p *= inv_z2
    return (cur - 0.5) * cmath.log(cur) - cur + HALF_LOG_2PI + poly - log_acc


def riemann_siegel_theta(t: float) -> float:
    return log_gamma_complex(complex(0.25, 0.5 * t)).imag - 0.5 * t * LOG_PI


def chi_factor(s: complex) -> complex:
    lg = (s - 0.5) * LOG_PI + log_gamma_complex(0.5 * (1.0 - s)) - log_gamma_complex(0.5 * s)
    return cmath.exp(lg)


class NativeTiltedMellinZeta:
    """Zero-table native Riemann zeta(s) engine (exact parity with v3.42A)."""

    PROFILES: Dict[str, Tuple[float, float, float, float]] = {
        "fast_scan": (0.025, 1.60, 0.28, 36.0),
        "primary": (0.015, 1.50, 0.22, 42.0),
        "cross_check": (0.024, 1.25, 0.19, 42.0),
    }

    def __init__(self, ops: OpCounter) -> None:
        self.ops = ops
        self._b_even = [float(b) for b in _bernoulli_even_q(12)]

    def _zeta_em_low(self, s: complex, n_cut: int = 48) -> complex:
        N = max(n_cut, int(abs(s.imag) * 0.65) + 36)
        acc = 0.0j
        for n in range(1, N):
            acc += n ** (-s)
        ns = N ** (-s)
        acc += 0.5 * ns + (N * ns) / (s - 1.0)
        term = s * ns / float(N)
        inv_n2 = 1.0 / float(N * N)
        fact = 2.0
        for k, b2k in enumerate(self._b_even, start=1):
            acc += (b2k / fact) * term
            term *= (s + 2 * k - 1) * (s + 2 * k) * inv_n2
            fact *= float((2 * k + 1) * (2 * k + 2))
        return acc

    def _split_components(
        self, s: complex, profile: str, critical_half_only: bool = False
    ) -> Tuple[complex, complex, complex]:
        alpha, c_shift, h, decay_cut = self.PROFILES[profile]
        t = s.imag
        y_max = math.sqrt(decay_cut / alpha)
        M = int(math.ceil(y_max / h))

        lg_s2 = log_gamma_complex(0.5 * s)
        lg_1ms2 = lg_s2.conjugate() if critical_half_only else log_gamma_complex(0.5 * (1.0 - s))

        n0 = math.sqrt(max(t, 1.0) / TWO_PI)
        n_split = int(math.floor(n0))
        ratio = math.exp(math.sqrt(decay_cut * 4.0 * alpha))
        N_hi = max(16, int(math.ceil(n0 * ratio)) + 10)
        N_lo = min(n_split, max(0, int(math.floor(n0 / ratio)) - 2))

        fac = h / TWO_PI
        wLp: List[complex] = []
        wRp: List[complex] = []
        wLm: List[complex] = []
        wRm: List[complex] = []
        for j in range(-M, M + 1):
            y = j * h
            wR = complex(c_shift, y)
            wL = complex(-c_shift, y)
            gwRp = cmath.exp(complex(0.0, -PI_QUARTER) * wR + alpha * (wR * wR))
            gamRp = cmath.exp(log_gamma_complex(0.5 * (s + wR)) - lg_s2 - 0.5 * wR * LOG_PI)
            wRp.append(fac * gamRp * gwRp / wR)
            gwLp = cmath.exp(complex(0.0, -PI_QUARTER) * wL + alpha * (wL * wL))
            gamLp = cmath.exp(log_gamma_complex(0.5 * (s + wL)) - lg_s2 - 0.5 * wL * LOG_PI)
            wLp.append(fac * gamLp * gwLp / wL)
            if not critical_half_only:
                gwRm = cmath.exp(complex(0.0, +PI_QUARTER) * wR + alpha * (wR * wR))
                gamRm = cmath.exp(log_gamma_complex(0.5 * (1.0 - s + wR)) - lg_1ms2 - 0.5 * wR * LOG_PI)
                wRm.append(fac * gamRm * gwRm / wR)
                gwLm = cmath.exp(complex(0.0, +PI_QUARTER) * wL + alpha * (wL * wL))
                gamLm = cmath.exp(log_gamma_complex(0.5 * (1.0 - s + wL)) - lg_1ms2 - 0.5 * wL * LOG_PI)
                wLm.append(fac * gamLm * gwLm / wL)

        sum_p = 0.0j
        sum_m = 0.0j
        one_m_s = 1.0 - s

        for n in range(1, N_lo + 1):
            ln_n = _get_log_int(n)
            sum_p += cmath.exp(-s * ln_n)
            if not critical_half_only:
                sum_m += cmath.exp(-one_m_s * ln_n)

        for n in range(N_lo + 1, n_split + 1):
            ln_n = _get_log_int(n)
            q = cmath.exp(complex(0.0, -h * ln_n))
            cur = 1.0 + 0.0j
            vp = wLp[M]
            if critical_half_only:
                for k in range(1, M + 1):
                    cur *= q
                    vp += wLp[M + k] * cur + wLp[M - k] * cur.conjugate()
                sum_p += cmath.exp(-s * ln_n) * (1.0 + math.exp(c_shift * ln_n) * vp)
            else:
                vm = wLm[M]
                for k in range(1, M + 1):
                    cur *= q
                    cc = cur.conjugate()
                    vp += wLp[M + k] * cur + wLp[M - k] * cc
                    vm += wLm[M + k] * cur + wLm[M - k] * cc
                npc = math.exp(c_shift * ln_n)
                sum_p += cmath.exp(-s * ln_n) * (1.0 + npc * vp)
                sum_m += cmath.exp(-one_m_s * ln_n) * (1.0 + npc * vm)

        for n in range(n_split + 1, N_hi + 1):
            ln_n = _get_log_int(n)
            q = cmath.exp(complex(0.0, -h * ln_n))
            cur = 1.0 + 0.0j
            vp = wRp[M]
            if critical_half_only:
                for k in range(1, M + 1):
                    cur *= q
                    vp += wRp[M + k] * cur + wRp[M - k] * cur.conjugate()
                sum_p += cmath.exp(-s * ln_n) * (math.exp(-c_shift * ln_n) * vp)
            else:
                vm = wRm[M]
                for k in range(1, M + 1):
                    cur *= q
                    cc = cur.conjugate()
                    vp += wRp[M + k] * cur + wRp[M - k] * cc
                    vm += wRm[M + k] * cur + wRm[M - k] * cc
                nmc = math.exp(-c_shift * ln_n)
                sum_p += cmath.exp(-s * ln_n) * (nmc * vp)
                sum_m += cmath.exp(-one_m_s * ln_n) * (nmc * vm)

        if critical_half_only:
            sum_m = sum_p.conjugate()

        log_pref = 0.5 * s * LOG_PI - lg_s2
        arg1 = log_pref + complex(0.0, PI_QUARTER) * s + alpha * (s * s)
        arg2 = log_pref - complex(0.0, PI_QUARTER) * one_m_s + alpha * (one_m_s * one_m_s)
        p1 = cmath.exp(arg1) / s if arg1.real > -700.0 else 0.0j
        p2 = cmath.exp(arg2) / one_m_s if arg2.real > -700.0 else 0.0j
        return sum_p, sum_m, (p1 + p2)

    def zeta(self, s: complex, profile: str = "primary") -> complex:
        self.ops.inc("tilted_mellin_zeta_evals")
        if s.imag < 0.0:
            return self.zeta(s.conjugate(), profile=profile).conjugate()
        if s.imag < 150.0:
            n_cut = 48 if profile == "primary" else (64 if profile == "cross_check" else 36)
            return self._zeta_em_low(s, n_cut=n_cut)
        if abs(s.real - 0.5) < 1e-15:
            sp_val, sm_val, pole_corr = self._split_components(s, profile, critical_half_only=True)
            return sp_val + chi_factor(s) * sm_val - pole_corr
        sp_val, sm_val, pole_corr = self._split_components(s, profile, critical_half_only=False)
        return sp_val + chi_factor(s) * sm_val - pole_corr

    def hardy_Z(self, t: float, profile: str = "fast_scan") -> float:
        self.ops.inc("hardy_Z_native_evals")
        s = complex(0.5, t)
        rot = cmath.exp(complex(0.0, riemann_siegel_theta(t)))
        if t < 150.0:
            n_cut = 48 if profile == "primary" else 36
            return (rot * self._zeta_em_low(s, n_cut=n_cut)).real
        sp_val, _, pole_corr = self._split_components(s, profile, critical_half_only=True)
        return 2.0 * (rot * sp_val).real - (rot * pole_corr).real

    def _bisect_bracket(self, a: float, b: float, za: float) -> Tuple[float, complex, complex]:
        for _ in range(50):
            mid = 0.5 * (a + b)
            zm = self.hardy_Z(mid, "primary")
            if za * zm <= 0.0:
                b = mid
            else:
                a, za = mid, zm
        t_star = 0.5 * (a + b)
        zp = self.zeta(complex(0.5, t_star), "primary")
        zc = self.zeta(complex(0.5, t_star), "cross_check")
        self.ops.inc("native_critical_zeros_located")
        return t_star, zp, zc

    def locate_indexed_zeros(self, targets: Sequence[int]) -> Dict[int, Dict[str, Any]]:
        max_idx = max(targets)
        want = set(targets)
        found: Dict[int, Dict[str, Any]] = {}
        t0 = 10.0
        z0 = self.hardy_Z(t0, "fast_scan")
        step = 0.12
        idx = 0
        while idx < max_idx:
            t1 = t0 + step
            z1 = self.hardy_Z(t1, "fast_scan")
            if z0 * z1 <= 0.0:
                idx += 1
                if idx in want:
                    t_star, zp, zc = self._bisect_bracket(t0, t1, z0)
                    found[idx] = {
                        "zero_ordinal": idx,
                        "bracket_lo": float_to_qpair(t0, 10, 6),
                        "bracket_hi": float_to_qpair(t1, 10, 6),
                        "t_zero_native": float_to_qpair(t_star, 14, 12),
                        "t_val_exact_f": t_star,
                        "abs_zeta_primary": float_to_qpair(abs(zp), 6, 12, 24),
                        "contour_cross_check_diff": float_to_qpair(abs(zp - zc), 6, 12, 24),
                    }
            t0, z0 = t1, z1
        return found

    def locate_next_zero_above(self, t_start: float, step: float = 0.08, max_steps: int = 80) -> Dict[str, Any]:
        t0 = t_start
        z0 = self.hardy_Z(t0, "fast_scan")
        for _ in range(max_steps):
            t1 = t0 + step
            z1 = self.hardy_Z(t1, "fast_scan")
            if z0 * z1 <= 0.0:
                t_star, zp, zc = self._bisect_bracket(t0, t1, z0)
                return {
                    "scan_start": float_to_qpair(t_start, 10, 6),
                    "t_zero_native": float_to_qpair(t_star, 14, 12),
                    "t_val_exact_f": t_star,
                    "abs_zeta_primary": float_to_qpair(abs(zp), 6, 12, 24),
                    "contour_cross_check_diff": float_to_qpair(abs(zp - zc), 6, 12, 24),
                }
            t0, z0 = t1, z1
        raise RuntimeError(f"No Hardy-Z sign change from {t_start}")


# ---------------------------------------------------------------------------
# 3. C++17 Native `#016 bPulse` + `#171 extendBankLead` Kernel (Tracks 1-3)
# ---------------------------------------------------------------------------

CPP_KERNEL_SOURCE = r"""
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <omp.h>
#include <string>
#include <vector>

using cpx = std::complex<long double>;
static constexpr long double TWO_PI_L = 6.283185307179586476925286766559005768L;

static inline uint32_t isqrt_u64(uint64_t n) {
    if (n < 2) return (uint32_t)n;
    uint64_t x = (uint64_t)std::sqrt((double)n);
    while ((x + 1) * (x + 1) <= n) ++x;
    while (x * x > n) --x;
    return (uint32_t)x;
}

static inline uint32_t bpulse_016(uint32_t q, uint32_t base, uint32_t slot) {
    uint32_t x = base + slot;
    return (x / q) - ((x - 1U) / q);
}

static constexpr uint64_t FACT_MARKS[15] = {
    1ULL, 1ULL, 2ULL, 6ULL, 24ULL, 120ULL, 720ULL, 5040ULL,
    40320ULL, 362880ULL, 3628800ULL, 39916800ULL, 479001600ULL,
    6227020800ULL, 87178291200ULL
};

static constexpr int N_SIG = 6;
static constexpr int N_W = 3;
static const char* SIG_NAMES[N_SIG] = {"0.501", "0.505", "0.51", "0.52", "0.55", "0.60"};
static const double SIG_VALS[N_SIG] = {0.501, 0.505, 0.51, 0.52, 0.55, 0.60};
static const char* W_NAMES[N_W] = {"w5", "w7", "w9"};

static inline void eval_smoothsteps(uint64_t n, uint64_t X0, double inv_W, double out[N_W]) {
    double u = (double)(n - X0) * inv_W;
    double u2 = u * u;
    double u3 = u2 * u;
    double u4 = u2 * u2;
    double u5 = u4 * u;
    out[0] = 1.0 - u3 * (10.0 - 15.0 * u + 6.0 * u2);
    out[1] = 1.0 - u4 * (35.0 - 84.0 * u + 70.0 * u2 - 20.0 * u3);
    out[2] = 1.0 - u5 * (126.0 - 420.0 * u + 540.0 * u2 - 315.0 * u3 + 70.0 * u4);
}

static inline long double cos_angle(const cpx& a, const cpx& b) {
    long double na = std::abs(a), nb = std::abs(b);
    if (na <= 1e-30L || nb <= 1e-30L) return 0.0L;
    long double v = (a * std::conj(b)).real() / (na * nb);
    if (v > 1.0L) v = 1.0L;
    if (v < -1.0L) v = -1.0L;
    return v;
}

static bool is_knot(int scheme_id, uint32_t q) {
    if (scheme_id == 0) return (q > 0U && (q % 900U) == 0U); // wave_W900
    if (scheme_id == 1) { // fLogQ_rung
        for (int i = 0; i < 15; ++i) {
            if (FACT_MARKS[i] == (uint64_t)q) return true;
        }
        return false;
    }
    return false; // adaptive_B1: zero interior knots => single packet [q0, Q)
}

static std::vector<uint32_t> build_cuts(int scheme_id, uint32_t q_lo, uint32_t Q_max) {
    std::vector<uint32_t> cuts;
    if (q_lo >= Q_max) {
        cuts.push_back(Q_max);
        return cuts;
    }
    cuts.push_back(q_lo);
    if (scheme_id == 0) {
        for (uint32_t k = (q_lo / 900U + 1U) * 900U; k < Q_max; k += 900U) cuts.push_back(k);
    } else if (scheme_id == 1) {
        for (int i = 0; i < 15; ++i) {
            if (FACT_MARKS[i] > q_lo && FACT_MARKS[i] < Q_max) cuts.push_back((uint32_t)FACT_MARKS[i]);
        }
    }
    cuts.push_back(Q_max);
    return cuts;
}

struct ZetaFreeSel {
    uint32_t q0_sel;
    int tail_pkts;
    int valid;
    long double s_free;
    long double abs_h_free;
    long double pkt_tail_norm;
    long double abs_tail_sum;
    long double delta_tri;
    long double m_abs_nc;
    long double m_abs_oracle;
    long double cos_tail_zt;
    long double cos_tail_zh;
    long double err_sq_id_max;
    int b1_iff_checks;
    int b1_iff_mismatches;
    long double max_slack_viol;
};

// Strictly zeta-FREE O(Q) cut selector over 2 <= q0 < Q (tail_packets > 0 enforced!).
// Selects q0 maximizing S_free(q0) = ||Z * H_star - tailSum(q0)|| - packetTailNorm(q0)
// using ZERO access to zeta(s) or target! Only AFTER selecting q0_sel does it evaluate
// the true non-circular & oracle diagnostics at q0_sel (plus checks B=1 / B>=2 identities).
static ZetaFreeSel select_zeta_free_cut(
    int scheme_id,
    uint32_t Q_max,
    const cpx& Zv,
    const cpx& H_star,
    const cpx& target,
    const std::vector<cpx>& aq
) {
    ZetaFreeSel res{};
    res.q0_sel = 0;
    res.tail_pkts = 0;
    res.valid = 0;
    res.s_free = -1e100L;
    res.err_sq_id_max = 0.0L;
    res.b1_iff_checks = 0;
    res.b1_iff_mismatches = 0;
    res.max_slack_viol = 0.0L;
    if (Q_max <= 2U) return res;

    const cpx Z_Hstar = Zv * H_star;
    const cpx Z_tgt = Zv * target;
    const long double abs_Z = std::abs(Zv);
    const long double abs_Ztgt = std::abs(Z_tgt);
    const long double defect = abs_Z * std::abs(target - H_star);

    cpx tail_sum(0.0L);
    cpx cur_pkt(0.0L);
    long double full_suffix_l1 = 0.0L;
    int full_suffix_cnt = 0;

    cpx best_tail_sum(0.0L);
    long double best_tL1 = 0.0L;
    long double best_abs_hf = 0.0L;
    int best_pkts = 0;
    uint32_t best_q = 0U;
    long double best_sfree = -1e100L;

    for (uint32_t q = Q_max - 1U; q >= 2U; --q) {
        tail_sum += aq[q];
        cur_pkt += aq[q];
        long double t_l1 = full_suffix_l1 + std::abs(cur_pkt);
        int n_pkts = full_suffix_cnt + 1;
        cpx h_free = Z_Hstar - tail_sum;
        long double abs_hf = std::abs(h_free);
        long double s_free = abs_hf - t_l1;

        // Verify algebraic identities on every swept cut
        long double abs_ts = std::abs(tail_sum);
        long double d_tri = t_l1 - abs_ts;
        long double m_or = std::abs(Z_tgt - tail_sum) - t_l1;
        long double viol = m_or - (abs_Ztgt - d_tri);
        if (viol > res.max_slack_viol) res.max_slack_viol = viol;
        if (n_pkts == 1) {
            long double lhs_sq = std::norm(Z_tgt - tail_sum) - std::norm(tail_sum);
            long double rhs_sq = std::norm(Z_tgt) - 2.0L * (std::conj(tail_sum) * Z_tgt).real();
            long double sq_err = std::abs(lhs_sq - rhs_sq);
            if (sq_err > res.err_sq_id_max) res.err_sq_id_max = sq_err;
            // Sign equivalence away from machine-precision zero
            if (std::abs(m_or) > 1e-12L && std::abs(rhs_sq) > 1e-12L) {
                res.b1_iff_checks += 1;
                if ((m_or > 0.0L) != (rhs_sq > 0.0L)) res.b1_iff_mismatches += 1;
            }
        }

        // Strict zeta-FREE selection criterion: maximize S_free(q)
        if (s_free > best_sfree) {
            best_sfree = s_free;
            best_q = q;
            best_pkts = n_pkts;
            best_tL1 = t_l1;
            best_abs_hf = abs_hf;
            best_tail_sum = tail_sum;
        }
        if (q > 2U && is_knot(scheme_id, q)) {
            full_suffix_l1 += std::abs(cur_pkt);
            full_suffix_cnt += 1;
            cur_pkt = cpx(0.0L);
        }
    }

    res.valid = 1;
    res.q0_sel = best_q;
    res.tail_pkts = best_pkts;
    res.s_free = best_sfree;
    res.abs_h_free = best_abs_hf;
    res.pkt_tail_norm = best_tL1;
    res.abs_tail_sum = std::abs(best_tail_sum);
    res.delta_tri = best_tL1 - res.abs_tail_sum;
    res.m_abs_nc = best_sfree - defect;
    res.m_abs_oracle = std::abs(Z_tgt - best_tail_sum) - best_tL1;
    res.cos_tail_zt = cos_angle(best_tail_sum, Z_tgt);
    res.cos_tail_zh = cos_angle(best_tail_sum, Z_Hstar);
    return res;
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    uint32_t max_N = (uint32_t)std::stoul(argv[1]);
    uint32_t sq_lim = isqrt_u64(max_N) + 1U;

    // Step 1: Native #016 bPulse frozen prime head up to sq_lim = isqrt(max_N) + 1
    std::vector<uint32_t> bank;
    bank.push_back(2U);
    uint64_t bpulse_ops = 0;
    {
        uint32_t m = 2U;
        while (m < sq_lim) {
            uint64_t t64 = (uint64_t)m * (uint64_t)m;
            uint32_t t = (t64 > (uint64_t)sq_lim) ? sq_lim : (uint32_t)t64;
            size_t lead_n = bank.size();
            for (uint32_t x = m + 1U; x <= t; ++x) {
                bool unhit = true;
                for (size_t i = 0; i < lead_n; ++i) {
                    uint32_t q = bank[i];
                    if ((uint64_t)q * q > x) break;
                    ++bpulse_ops;
                    if (bpulse_016(q, m, x - m)) { unhit = false; break; }
                }
                if (unhit) bank.push_back(x);
            }
            m = t;
        }
    }

    // Step 2: Native #171 extendBankLead quotient-shear segmented wave for ml_code[1..max_N]
    // Compact code: +/-2 => squarefree (lam = +/-1, mu = +/-1); +/-1 => non-sqfree (lam = +/-1, mu = 0)
    std::vector<int8_t> ml_code(max_N + 1, 0);
    ml_code[1] = 2;
    const uint32_t SEG = 1U << 19;
    uint32_t n_segs = (uint32_t)(((uint64_t)max_N + SEG - 1ULL) / SEG);
    uint64_t pi_210 = 0, pi_2310 = 0, pi_30030 = 0, pi_510510 = 0;

    #pragma omp parallel num_threads(6) reduction(+:pi_210,pi_2310,pi_30030,pi_510510)
    {
        std::vector<uint32_t> rem(SEG);
        std::vector<uint8_t> bo(SEG), sf(SEG);
        #pragma omp for schedule(static)
        for (uint32_t si = 0; si < n_segs; ++si) {
            uint64_t L = (uint64_t)si * SEG + 1ULL;
            uint64_t R = std::min<uint64_t>((uint64_t)max_N, L + SEG - 1ULL);
            uint32_t len = (uint32_t)(R - L + 1ULL);
            for (uint32_t i = 0; i < len; ++i) {
                rem[i] = (uint32_t)(L + i);
                bo[i] = 0;
                sf[i] = 1;
            }
            for (uint32_t q : bank) {
                if ((uint64_t)q * q > R) break;
                uint64_t start = ((L + q - 1ULL) / q) * q;
                for (uint64_t m = start; m <= R; m += q) {
                    uint32_t idx = (uint32_t)(m - L);
                    uint32_t r = rem[idx] / q;
                    uint8_t b = bo[idx] + 1;
                    if (r % q == 0) {
                        sf[idx] = 0;
                        do { r /= q; ++b; } while (r % q == 0);
                    }
                    rem[idx] = r;
                    bo[idx] = b;
                }
            }
            for (uint32_t i = 0; i < len; ++i) {
                uint64_t x = L + i;
                if (x == 1ULL) { ml_code[1] = 2; continue; }
                uint8_t b = bo[i] + (rem[i] > 1U ? 1 : 0);
                int8_t lv = (b & 1) ? -1 : 1;
                ml_code[x] = sf[i] ? (int8_t)(2 * lv) : lv;
                if (b == 1) {
                    if (x <= 210ULL) ++pi_210;
                    if (x <= 2310ULL) ++pi_2310;
                    if (x <= 30030ULL) ++pi_30030;
                    if (x <= 510510ULL) ++pi_510510;
                }
            }
        }
    }

    // Spot-check factorization against direct trial division by bank
    uint32_t check_mismatches = 0;
    uint32_t cks[12] = {
        1U, 2U, 4U, 30U, 210U, 900U, 510510U, 1426830U,
        8557398U, 23754630U, 63345680U, max_N
    };
    for (uint32_t x : cks) {
        if (x > max_N) continue;
        uint32_t cur = x; int bo = 0; bool sqf = true;
        for (uint32_t q : bank) {
            if ((uint64_t)q * q > cur) break;
            int e = 0;
            while (cur % q == 0) { cur /= q; ++e; }
            if (e >= 2) sqf = false;
            bo += e;
        }
        if (cur > 1) ++bo;
        int8_t el = (bo & 1) ? -1 : 1;
        int8_t ec = sqf ? (int8_t)(2 * el) : el;
        if (ml_code[x] != ec) ++check_mismatches;
    }

    std::printf("META %u %zu %llu %llu %llu %llu %llu %u\n",
        max_N, bank.size(), (unsigned long long)bpulse_ops,
        (unsigned long long)pi_210, (unsigned long long)pi_2310,
        (unsigned long long)pi_30030, (unsigned long long)pi_510510,
        check_mismatches);

    std::string mode_tag;
    while (std::cin >> mode_tag) {
        if (mode_tag != "JOB") break;
        std::string h_label, alpha_lbl;
        double t_val;
        uint64_t c_mult, a_num, a_den;
        int do_full_cuts;
        std::cin >> h_label >> t_val >> c_mult >> a_num >> a_den >> alpha_lbl >> do_full_cuts;

        cpx zs_arr[N_SIG], z2s_arr[N_SIG], r_px_arr[N_SIG];
        for (int si = 0; si < N_SIG; ++si) {
            double zr, zi, z2r, z2i;
            std::cin >> zr >> zi >> z2r >> z2i;
            zs_arr[si] = cpx((long double)zr, (long double)zi);
            z2s_arr[si] = cpx((long double)z2r, (long double)z2i);
            r_px_arr[si] = zs_arr[si] / z2s_arr[si];
        }

        uint64_t k_hor = (uint64_t)std::ceil(t_val / (double)TWO_PI_L);
        uint64_t X0 = c_mult * k_hor * (k_hor + 1ULL);
        uint64_t Xe = (X0 * (a_num + a_den)) / a_den;
        uint64_t W_tail = Xe - X0;
        double inv_W = 1.0 / (double)W_tail;
        uint32_t Se = isqrt_u64(Xe);
        uint32_t Q_max = (uint32_t)(Xe / (uint64_t)(Se + 1U));
        uint32_t sq_Q = isqrt_u64(Q_max);

        // Precompute sharp H_mu, H_148 and GEM-04 sawtooth prefix sums up to Q_max
        std::vector<cpx> H_mu[N_SIG], H_148[N_SIG];
        std::vector<cpx> pulse_X0[N_SIG], saw_ex_X0[N_SIG], pulse_900[N_SIG];
        std::vector<long double> pulse_L1_X0[N_SIG], saw_cap_X0[N_SIG], saw_cap_900[N_SIG];
        for (int si = 0; si < N_SIG; ++si) {
            H_mu[si].assign(Q_max + 1, 0.0L);
            H_148[si].assign(Q_max + 1, 0.0L);
            pulse_X0[si].assign(Q_max + 1, 0.0L);
            saw_ex_X0[si].assign(Q_max + 1, 0.0L);
            pulse_900[si].assign(Q_max + 1, 0.0L);
            pulse_L1_X0[si].assign(Q_max + 1, 0.0L);
            saw_cap_X0[si].assign(Q_max + 1, 0.0L);
            saw_cap_900[si].assign(Q_max + 1, 0.0L);
        }
        for (uint32_t q = 1; q <= Q_max; ++q) {
            long double lq = std::log((long double)q);
            long double ang = -(long double)t_val * lq;
            long double ca = std::cos(ang), sa = std::sin(ang);
            bool sf = (ml_code[q] == 2 || ml_code[q] == -2);
            uint64_t cnt_x0 = X0 / (uint64_t)q;
            uint64_t rem_x0 = X0 % (uint64_t)q;
            uint64_t cnt_900 = 900ULL / (uint64_t)q;
            uint64_t rem_900 = 900ULL % (uint64_t)q;
            long double osc_cap = (long double)(q - 1U) / (long double)q;
            long double sd_x0 = -((long double)rem_x0) / (long double)q;
            for (int si = 0; si < N_SIG; ++si) {
                long double amp = std::exp(-(long double)SIG_VALS[si] * lq);
                cpx qms(amp * ca, amp * sa);
                H_mu[si][q] = H_mu[si][q - 1] + qms;
                H_148[si][q] = sf ? (H_148[si][q - 1] + qms) : H_148[si][q - 1];
                if (sf) {
                    cpx q_1ms = qms * (long double)q;
                    long double amp_1ms = amp * (long double)q;
                    pulse_X0[si][q] = pulse_X0[si][q - 1] + q_1ms * (long double)cnt_x0;
                    saw_ex_X0[si][q] = saw_ex_X0[si][q - 1] + q_1ms * sd_x0;
                    pulse_L1_X0[si][q] = pulse_L1_X0[si][q - 1] + amp_1ms * (long double)cnt_x0;
                    saw_cap_X0[si][q] = saw_cap_X0[si][q - 1] + (rem_x0 == 0ULL ? 0.0L : amp_1ms * osc_cap);
                    pulse_900[si][q] = pulse_900[si][q - 1] + q_1ms * (long double)cnt_900;
                    saw_cap_900[si][q] = saw_cap_900[si][q - 1] + (rem_900 == 0ULL ? 0.0L : amp_1ms * osc_cap);
                } else {
                    pulse_X0[si][q] = pulse_X0[si][q - 1];
                    saw_ex_X0[si][q] = saw_ex_X0[si][q - 1];
                    pulse_L1_X0[si][q] = pulse_L1_X0[si][q - 1];
                    saw_cap_X0[si][q] = saw_cap_X0[si][q - 1];
                    pulse_900[si][q] = pulse_900[si][q - 1];
                    saw_cap_900[si][q] = saw_cap_900[si][q - 1];
                }
            }
        }

        // Collect sorted unique flat-prefix checkpoint indices
        std::vector<uint32_t> M_list;
        M_list.reserve(Q_max + 4);
        M_list.push_back(Se);
        M_list.push_back((uint32_t)X0);
        for (uint32_t q = 2; q <= Q_max; ++q) M_list.push_back((uint32_t)(X0 / q));
        std::sort(M_list.begin(), M_list.end());
        M_list.erase(std::unique(M_list.begin(), M_list.end()), M_list.end());
        const size_t n_cp = M_list.size();

        const uint32_t BLK = 65536U;
        uint32_t n_blks = (uint32_t)((Xe + BLK - 1ULL) / BLK);
        int n_thr = (n_blks >= 6U) ? 6 : 1;

        std::vector<uint32_t> cp_lo(n_blks), cp_hi(n_blks);
        for (uint32_t b = 0; b < n_blks; ++b) {
            uint32_t L = b * BLK + 1U;
            uint32_t R = (uint32_t)std::min<uint64_t>(Xe, (uint64_t)(b + 1U) * BLK);
            cp_lo[b] = (uint32_t)(std::lower_bound(M_list.begin(), M_list.end(), L) - M_list.begin());
            cp_hi[b] = (uint32_t)(std::upper_bound(M_list.begin(), M_list.end(), R) - M_list.begin());
        }

        std::vector<std::array<cpx, N_SIG>> blk_mu(n_blks), blk_lam(n_blks);
        std::vector<std::array<cpx, N_SIG>> blk_hmu(n_blks), blk_h148(n_blks), blk_h2s(n_blks);
        std::vector<std::array<cpx, N_SIG>> cp_mu(n_cp), cp_lam(n_cp);
        std::vector<std::array<cpx, N_SIG>> cp_hmu(n_cp), cp_h148(n_cp), cp_h2s(n_cp);

        constexpr size_t STRIDE = (size_t)(N_SIG * N_W);
        struct ThrBuf {
            std::array<std::array<cpx, N_W>, N_SIG> Z_mu{}, Z_148{};
            std::array<std::array<cpx, N_W>, N_SIG> Hs_mu{}, Hs_148{}, Hs_2s{};
            std::vector<double> Dt_148_re, Dt_148_im, Dt_mu_re, Dt_mu_im;
        };
        std::vector<ThrBuf> tbuf(n_thr);
        const size_t flat_sz = (size_t)(Q_max + 1U) * STRIDE;
        for (int tid = 0; tid < n_thr; ++tid) {
            tbuf[tid].Dt_148_re.assign(flat_sz, 0.0);
            tbuf[tid].Dt_148_im.assign(flat_sz, 0.0);
            tbuf[tid].Dt_mu_re.assign(flat_sz, 0.0);
            tbuf[tid].Dt_mu_im.assign(flat_sz, 0.0);
        }

        #pragma omp parallel num_threads(n_thr)
        {
            int tid = omp_get_thread_num();
            ThrBuf& tb = tbuf[tid];
            double* dt148_r = tb.Dt_148_re.data();
            double* dt148_i = tb.Dt_148_im.data();
            double* dtmu_r = tb.Dt_mu_re.data();
            double* dtmu_i = tb.Dt_mu_im.data();
            for (uint32_t b = (uint32_t)tid; b < n_blks; b += (uint32_t)n_thr) {
                uint32_t L = b * BLK + 1U;
                uint32_t R = (uint32_t)std::min<uint64_t>(Xe, (uint64_t)(b + 1U) * BLK);
                uint32_t cp_p = cp_lo[b], cp_e = cp_hi[b];
                cpx cur_mu[N_SIG] = {}, cur_lam[N_SIG] = {};
                cpx cur_hmu[N_SIG] = {}, cur_h148[N_SIG] = {}, cur_h2s[N_SIG] = {};

                for (uint32_t d = L; d <= R; ++d) {
                    long double ld = std::log((long double)d);
                    long double ang = std::remainder(-(long double)t_val * ld, TWO_PI_L);
                    double sa_d, ca_d;
                    sincos((double)ang, &sa_d, &ca_d);
                    double ca_2d = ca_d * ca_d - sa_d * sa_d;
                    double sa_2d = 2.0 * sa_d * ca_d;
                    double a0505 = std::exp(-0.505 * (double)ld);
                    double e004 = std::exp(-0.004 * (double)ld);
                    double e005 = std::exp(-0.005 * (double)ld);
                    double e015 = e005 * e005 * e005;
                    double e030 = e015 * e015;
                    double e050 = e030 * e005 * e005 * e005 * e005;
                    double av[N_SIG] = {
                        a0505 / e004,
                        a0505,
                        a0505 * e005,
                        a0505 * e015,
                        a0505 * e015 * e030,
                        a0505 * e015 * e030 * e050
                    };

                    int8_t code = ml_code[d];
                    double lsgn = (code > 0) ? 1.0 : -1.0;
                    bool sf = (code == 2 || code == -2);

                    double ltr[N_SIG], lti[N_SIG], pr[N_SIG], pi[N_SIG], p2r[N_SIG], p2i[N_SIG];
                    for (int si = 0; si < N_SIG; ++si) {
                        pr[si] = av[si] * ca_d;
                        pi[si] = av[si] * sa_d;
                        double av2 = av[si] * av[si];
                        p2r[si] = av2 * ca_2d;
                        p2i[si] = av2 * sa_2d;
                        ltr[si] = lsgn * pr[si];
                        lti[si] = lsgn * pi[si];
                        cpx lt_v((long double)ltr[si], (long double)lti[si]);
                        cpx pv((long double)pr[si], (long double)pi[si]);
                        cpx p2v((long double)p2r[si], (long double)p2i[si]);
                        cur_lam[si] += lt_v;
                        cur_hmu[si] += pv;
                        cur_h2s[si] += p2v;
                        if (sf) {
                            cur_mu[si] += lt_v;
                            cur_h148[si] += pv;
                        }
                    }

                    if (cp_p < cp_e && M_list[cp_p] == d) {
                        for (int si = 0; si < N_SIG; ++si) {
                            cp_mu[cp_p][si] = cur_mu[si];
                            cp_lam[cp_p][si] = cur_lam[si];
                            cp_hmu[cp_p][si] = cur_hmu[si];
                            cp_h148[cp_p][si] = cur_h148[si];
                            cp_h2s[cp_p][si] = cur_h2s[si];
                        }
                        ++cp_p;
                    }

                    if ((uint64_t)d >= Xe) continue;

                    if ((uint64_t)d > X0) {
                        double wv[N_W];
                        eval_smoothsteps((uint64_t)d, X0, inv_W, wv);
                        for (int si = 0; si < N_SIG; ++si) {
                            cpx lt_v((long double)ltr[si], (long double)lti[si]);
                            cpx pv((long double)pr[si], (long double)pi[si]);
                            cpx p2v((long double)p2r[si], (long double)p2i[si]);
                            for (int wi = 0; wi < N_W; ++wi) {
                                long double wl = (long double)wv[wi];
                                tb.Z_148[si][wi] += wl * lt_v;
                                tb.Hs_mu[si][wi] += wl * pv;
                                tb.Hs_2s[si][wi] += wl * p2v;
                                if (sf) {
                                    tb.Z_mu[si][wi] += wl * lt_v;
                                    tb.Hs_148[si][wi] += wl * pv;
                                }
                            }
                        }
                    }

                    if (d > Se) {
                        uint32_t q_hi = (uint32_t)((Xe - 1ULL) / (uint64_t)d);
                        if (q_hi >= 2U) {
                            if (q_hi > Q_max) q_hi = Q_max;
                            uint32_t q_lo = (uint32_t)(X0 / (uint64_t)d) + 1U;
                            if (q_lo < 2U) q_lo = 2U;
                            if (q_lo <= q_hi) {
                                if (sf) {
                                    for (uint32_t q = q_lo; q <= q_hi; ++q) {
                                        double wv[N_W];
                                        eval_smoothsteps((uint64_t)q * (uint64_t)d, X0, inv_W, wv);
                                        const double w0 = wv[0], w1 = wv[1], w2 = wv[2];
                                        size_t base = (size_t)q * STRIDE;
                                        for (int si = 0; si < N_SIG; ++si) {
                                            double rr = ltr[si], ii = lti[si];
                                            size_t idx0 = base + (size_t)(si * N_W);
                                            dt148_r[idx0]     += w0 * rr; dt148_i[idx0]     += w0 * ii;
                                            dt148_r[idx0 + 1] += w1 * rr; dt148_i[idx0 + 1] += w1 * ii;
                                            dt148_r[idx0 + 2] += w2 * rr; dt148_i[idx0 + 2] += w2 * ii;
                                            dtmu_r[idx0]      += w0 * rr; dtmu_i[idx0]      += w0 * ii;
                                            dtmu_r[idx0 + 1]  += w1 * rr; dtmu_i[idx0 + 1]  += w1 * ii;
                                            dtmu_r[idx0 + 2]  += w2 * rr; dtmu_i[idx0 + 2]  += w2 * ii;
                                        }
                                    }
                                } else {
                                    for (uint32_t q = q_lo; q <= q_hi; ++q) {
                                        double wv[N_W];
                                        eval_smoothsteps((uint64_t)q * (uint64_t)d, X0, inv_W, wv);
                                        const double w0 = wv[0], w1 = wv[1], w2 = wv[2];
                                        size_t base = (size_t)q * STRIDE;
                                        for (int si = 0; si < N_SIG; ++si) {
                                            double rr = ltr[si], ii = lti[si];
                                            size_t idx0 = base + (size_t)(si * N_W);
                                            dt148_r[idx0]     += w0 * rr; dt148_i[idx0]     += w0 * ii;
                                            dt148_r[idx0 + 1] += w1 * rr; dt148_i[idx0 + 1] += w1 * ii;
                                            dt148_r[idx0 + 2] += w2 * rr; dt148_i[idx0 + 2] += w2 * ii;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                for (int si = 0; si < N_SIG; ++si) {
                    blk_mu[b][si] = cur_mu[si];
                    blk_lam[b][si] = cur_lam[si];
                    blk_hmu[b][si] = cur_hmu[si];
                    blk_h148[b][si] = cur_h148[si];
                    blk_h2s[b][si] = cur_h2s[si];
                }
            }
        }

        cpx run_mu[N_SIG] = {}, run_lam[N_SIG] = {}, run_hmu[N_SIG] = {}, run_h148[N_SIG] = {}, run_h2s[N_SIG] = {};
        for (uint32_t b = 0; b < n_blks; ++b) {
            for (uint32_t idx = cp_lo[b]; idx < cp_hi[b]; ++idx) {
                for (int si = 0; si < N_SIG; ++si) {
                    cp_mu[idx][si] += run_mu[si];
                    cp_lam[idx][si] += run_lam[si];
                    cp_hmu[idx][si] += run_hmu[si];
                    cp_h148[idx][si] += run_h148[si];
                    cp_h2s[idx][si] += run_h2s[si];
                }
            }
            for (int si = 0; si < N_SIG; ++si) {
                run_mu[si] += blk_mu[b][si];
                run_lam[si] += blk_lam[b][si];
                run_hmu[si] += blk_hmu[b][si];
                run_h148[si] += blk_h148[b][si];
                run_h2s[si] += blk_h2s[b][si];
            }
        }

        auto cp_idx = [&](uint32_t m_val) -> size_t {
            auto it = std::lower_bound(M_list.begin(), M_list.end(), m_val);
            return (size_t)(it - M_list.begin());
        };
        const size_t idx_X0 = cp_idx((uint32_t)X0);
        const size_t idx_Se = cp_idx(Se);

        std::printf("JOBHDR %s %llu %s %.12f %llu %llu %llu %u %u\n",
            h_label.c_str(), (unsigned long long)c_mult, alpha_lbl.c_str(), t_val,
            (unsigned long long)k_hor, (unsigned long long)X0, (unsigned long long)Xe, Se, Q_max);

        for (int si = 0; si < N_SIG; ++si) {
            cpx zs = zs_arr[si], z2s = z2s_arr[si], r_px = r_px_arr[si];
            cpx HQ_mu = H_mu[si][Q_max], HQ_148 = H_148[si][Q_max];
            long double err_saw_X0 = std::abs(pulse_X0[si][Q_max] - ((long double)X0 * HQ_148 + saw_ex_X0[si][Q_max])) / (long double)X0;

            // Precompute m=2,3 fiber partial sums for peel23 ablation on ring_148
            std::vector<cpx> H2(Q_max + 1, 0.0L), H3(Q_max + 1, 0.0L);
            cpx m2_fac(0.0L), m3_fac(0.0L);
            if (sq_Q >= 2U) {
                long double lm = std::log(2.0L);
                long double amp = std::exp(-2.0L * (long double)SIG_VALS[si] * lm);
                long double ang = -2.0L * (long double)t_val * lm;
                m2_fac = cpx(-amp * std::cos(ang), -amp * std::sin(ang));
            }
            if (sq_Q >= 3U) {
                long double lm = std::log(3.0L);
                long double amp = std::exp(-2.0L * (long double)SIG_VALS[si] * lm);
                long double ang = -2.0L * (long double)t_val * lm;
                m3_fac = cpx(-amp * std::cos(ang), -amp * std::sin(ang));
            }
            for (uint32_t q = 1; q <= Q_max; ++q) {
                H2[q] = m2_fac * H_mu[si][q / 4U];
                H3[q] = m3_fac * H_mu[si][q / 9U];
            }

            std::printf("SIG %s %.12Le %.12Le %.12Le %.4Le\n",
                SIG_NAMES[si], std::abs(zs), std::abs(z2s), std::abs(r_px), err_saw_X0);

            for (int wi = 0; wi < N_W; ++wi) {
                int slot = si * N_W + wi;
                cpx hsm_mu = cp_hmu[idx_X0][si];
                cpx hsm_148 = cp_h148[idx_X0][si];
                cpx hsm_2s = cp_h2s[idx_X0][si];
                for (int tid = 0; tid < n_thr; ++tid) {
                    hsm_mu += tbuf[tid].Hs_mu[si][wi];
                    hsm_148 += tbuf[tid].Hs_148[si][wi];
                    hsm_2s += tbuf[tid].Hs_2s[si][wi];
                }
                cpx h_ratio_148 = hsm_mu / hsm_2s;

                for (int ring = 0; ring < 2; ++ring) {
                    const bool is148 = (ring == 0);
                    const char* rname = is148 ? "ring_148" : "mu_ring";
                    const auto& Hv = is148 ? H_148[si] : H_mu[si];
                    const cpx HQ = is148 ? HQ_148 : HQ_mu;
                    const cpx Hsm = is148 ? hsm_148 : hsm_mu;
                    const cpx Hrat = is148 ? h_ratio_148 : hsm_mu;
                    const cpx target = is148 ? r_px : zs;

                    cpx p_X0 = is148 ? cp_lam[idx_X0][si] : cp_mu[idx_X0][si];
                    cpx p_Se = is148 ? cp_lam[idx_Se][si] : cp_mu[idx_Se][si];
                    cpx Z_ramp(0.0L);
                    for (int tid = 0; tid < n_thr; ++tid) {
                        Z_ramp += is148 ? tbuf[tid].Z_148[si][wi] : tbuf[tid].Z_mu[si][wi];
                    }
                    cpx Zv = p_X0 + Z_ramp;

                    std::vector<cpx> Dt(Q_max + 1, 0.0L);
                    Dt[1] = (p_X0 - p_Se) + Z_ramp;
                    for (uint32_t q = 2; q <= Q_max; ++q) {
                        uint32_t q_cut = (uint32_t)(X0 / q);
                        cpx flat_t(0.0L);
                        if (q_cut > Se) {
                            size_t cpi = cp_idx(q_cut);
                            flat_t = (is148 ? cp_lam[cpi][si] : cp_mu[cpi][si]) - p_Se;
                        }
                        cpx rt(0.0L);
                        size_t idx = (size_t)q * STRIDE + (size_t)slot;
                        for (int tid = 0; tid < n_thr; ++tid) {
                            if (is148) {
                                rt += cpx((long double)tbuf[tid].Dt_148_re[idx], (long double)tbuf[tid].Dt_148_im[idx]);
                            } else {
                                rt += cpx((long double)tbuf[tid].Dt_mu_re[idx], (long double)tbuf[tid].Dt_mu_im[idx]);
                            }
                        }
                        Dt[q] = flat_t + rt;
                    }

                    cpx C_tail(0.0L);
                    std::vector<cpx> pq_arr(Q_max + 1, 0.0L);
                    for (uint32_t q = 1; q <= Q_max; ++q) {
                        if (is148 && !(ml_code[q] == 2 || ml_code[q] == -2)) continue;
                        cpx pq = Hv[q] - Hv[q - 1];
                        pq_arr[q] = pq;
                        C_tail += pq * Dt[q];
                    }

                    cpx low_lean = (Zv - Dt[1]) * target + C_tail - 1.0L;
                    cpx sad_term = (target - HQ) * Dt[1];
                    cpx tot_sad = sad_term + low_lean;
                    cpx a_head = (HQ - 1.0L) * (Dt[1] - Dt[2]);

                    std::vector<cpx> aq(Q_max, 0.0L), aq_p23;
                    if (is148) aq_p23.assign(Q_max, 0.0L);
                    cpx T_ab_int(0.0L);
                    for (uint32_t q = 2; q < Q_max; ++q) {
                        cpx dD = Dt[q] - Dt[q + 1];
                        aq[q] = (HQ - Hv[q]) * dD;
                        T_ab_int += aq[q];
                        if (is148) {
                            cpx d23 = ((H2[Q_max] - H2[q]) + (H3[Q_max] - H3[q])) * dD;
                            aq_p23[q] = aq[q] - d23;
                        }
                    }

                    cpx Z_tgt = Zv * target;
                    cpx lhs = Z_tgt - 1.0L;
                    long double err_ce = std::abs(lhs - (a_head + T_ab_int + tot_sad));
                    long double abs_Z = std::abs(Zv);
                    long double abs_HQ = std::abs(HQ);
                    long double abs_tgt_m_HQ = std::abs(target - HQ);
                    long double abs_tgt_m_Hsm = std::abs(target - Hsm);
                    long double abs_tgt_m_Hrat = std::abs(target - Hrat);
                    long double nc0_sharp = abs_Z * (abs_HQ - abs_tgt_m_HQ);
                    long double nc0_smooth = abs_Z * (std::abs(Hsm) - abs_tgt_m_Hsm);
                    long double nc0_ratio = abs_Z * (std::abs(Hrat) - abs_tgt_m_Hrat);

                    // Strictly zeta-free cut selectors (sharp HQ and factored smoothed Hrat)
                    ZetaFreeSel sel_sh_fl = select_zeta_free_cut(1, Q_max, Zv, HQ, target, aq);
                    ZetaFreeSel sel_sh_w9 = select_zeta_free_cut(0, Q_max, Zv, HQ, target, aq);
                    ZetaFreeSel sel_sh_b1 = select_zeta_free_cut(2, Q_max, Zv, HQ, target, aq);
                    ZetaFreeSel sel_rt_fl = select_zeta_free_cut(1, Q_max, Zv, Hrat, target, aq);
                    ZetaFreeSel sel_rt_w9 = select_zeta_free_cut(0, Q_max, Zv, Hrat, target, aq);
                    ZetaFreeSel sel_rt_b1 = select_zeta_free_cut(2, Q_max, Zv, Hrat, target, aq);

                    long double max_sq_err = std::max(sel_sh_b1.err_sq_id_max, sel_rt_b1.err_sq_id_max);
                    int tot_b1_chk = sel_sh_b1.b1_iff_checks + sel_rt_b1.b1_iff_checks;
                    int tot_b1_mis = sel_sh_b1.b1_iff_mismatches + sel_rt_b1.b1_iff_mismatches;
                    long double max_sl_viol = std::max(
                        std::max(sel_sh_fl.max_slack_viol, sel_sh_w9.max_slack_viol),
                        std::max(sel_sh_b1.max_slack_viol, sel_rt_fl.max_slack_viol)
                    );

                    std::printf("PROF %s %s %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.4Le %.4Le %.4Le %d %d\n",
                        W_NAMES[wi], rname,
                        std::abs(lhs), std::abs(Z_tgt), abs_Z, abs_HQ,
                        abs_tgt_m_HQ, abs_tgt_m_Hsm, abs_tgt_m_Hrat,
                        nc0_sharp, nc0_smooth, nc0_ratio,
                        std::abs(tot_sad), std::abs(low_lean),
                        err_ce, max_sq_err, max_sl_viol, tot_b1_chk, tot_b1_mis);

                    auto emit_sel = [&](const char* tag, const ZetaFreeSel& s) {
                        std::printf("SEL %s %s %s %u %d %d %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le\n",
                            W_NAMES[wi], rname, tag,
                            s.q0_sel, s.tail_pkts, s.valid,
                            s.s_free, s.abs_h_free, s.pkt_tail_norm, s.delta_tri,
                            s.m_abs_nc, s.m_abs_oracle, s.cos_tail_zt, s.cos_tail_zh);
                    };
                    emit_sel("sh_fLogQ", sel_sh_fl);
                    emit_sel("sh_W900", sel_sh_w9);
                    emit_sel("sh_B1", sel_sh_b1);
                    emit_sel("rt_fLogQ", sel_rt_fl);
                    emit_sel("rt_W900", sel_rt_w9);
                    emit_sel("rt_B1", sel_rt_b1);

                    // Prefix sums for fixed cuts (q0 = Q/4, q0 = 900)
                    std::vector<cpx> pref_aq(Q_max + 1, 0.0L), pref_pqD(Q_max + 1, 0.0L);
                    for (uint32_t q = 2; q < Q_max; ++q) pref_aq[q + 1] = pref_aq[q] + aq[q];
                    for (uint32_t q = 1; q <= Q_max; ++q) pref_pqD[q] = pref_pqD[q - 1] + pq_arr[q] * Dt[q];

                    uint32_t fixed_qs[2] = {Q_max / 4U, 900U};
                    const char* fixed_lbls[2] = {"q0_Qdiv4", "q0_900"};
                    int max_sc = (do_full_cuts != 0 && wi == 0) ? 2 : 1; // fLogQ always; add W900 on parity cells
                    int sc_order[2] = {1, 0}; // 1 = fLogQ_rung, 0 = wave_W900

                    for (int sci = 0; sci < max_sc; ++sci) {
                        int sc = sc_order[sci];
                        const char* sc_name = (sc == 1) ? "fLogQ_rung" : "wave_W900";
                        for (int fi = 0; fi < 2; ++fi) {
                            uint32_t q0_raw = fixed_qs[fi];
                            bool valid_int = (q0_raw >= 2U && q0_raw < Q_max);
                            if (!valid_int) {
                                std::printf("FCUT %s %s %s %s %u 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0\n",
                                    W_NAMES[wi], rname, sc_name, fixed_lbls[fi], q0_raw);
                                continue;
                            }
                            auto tcuts = build_cuts(sc, q0_raw, Q_max);
                            int n_pkts = (int)tcuts.size() - 1;
                            cpx tsum(0.0L);
                            long double tL1 = 0.0L;
                            for (int bi = 0; bi < n_pkts; ++bi) {
                                cpx ps = pref_aq[tcuts[bi + 1]] - pref_aq[tcuts[bi]];
                                tsum += ps;
                                tL1 += std::abs(ps);
                            }
                            cpx jh = a_head + tot_sad + (pref_aq[q0_raw] - pref_aq[2]);
                            cpx one_p_jh = 1.0L + jh;
                            cpx sum_tail_pD = pref_pqD[Q_max] - pref_pqD[q0_raw - 1U];
                            cpx tail_H = HQ - Hv[q0_raw - 1U];
                            cpx H_free_sh = Zv * HQ + sum_tail_pD - tail_H * Dt[q0_raw];
                            cpx H_free_sm = Zv * Hsm - tsum;
                            cpx H_free_rt = Zv * Hrat - tsum;

                            long double err_nc_sh = std::abs(one_p_jh - (H_free_sh + Zv * (target - HQ)));
                            long double err_nc_rt = std::abs(one_p_jh - (H_free_rt + Zv * (target - Hrat)));

                            long double m_abs = std::abs(one_p_jh) - tL1;
                            long double m_nc_sh = std::abs(H_free_sh) - abs_Z * abs_tgt_m_HQ - tL1;
                            long double m_nc_sm = std::abs(H_free_sm) - abs_Z * abs_tgt_m_Hsm - tL1;
                            long double m_nc_rt = std::abs(H_free_rt) - abs_Z * abs_tgt_m_Hrat - tL1;
                            long double d_tri = tL1 - std::abs(tsum);
                            long double cos_zt = cos_angle(tsum, Z_tgt);

                            // GEM-04 sawtooth & peel23 ablation on ring_148 (for Track 3 & parity)
                            long double t_bare_l1 = 0.0L, t_g04_x0_coh = 0.0L, t_g04_900_coh = 0.0L;
                            long double t_g04_x0_l1in = 0.0L, t_g04_x0_pb = 0.0L;
                            long double sawcap_x0_tot = 0.0L, sawcap_900_tot = 0.0L;
                            long double t_p23 = 0.0L, m_p23 = 0.0L, m_p23_nc = 0.0L;
                            if (is148 && do_full_cuts != 0) {
                                cpx sum_t23(0.0L);
                                for (int bi = 0; bi < n_pkts; ++bi) {
                                    uint32_t bl = tcuts[bi], br = tcuts[bi + 1];
                                    cpx p1p5(0.0L), inner_coh(0.0L);
                                    long double inner_g04_l1 = 0.0L, inner_pb_l1 = 0.0L;
                                    for (uint32_t q = bl; q < br; ++q) {
                                        p1p5 += aq_p23[q];
                                        sum_t23 += (aq[q] - aq_p23[q]);
                                        cpx dD = Dt[q] - Dt[q + 1];
                                        long double abs_dD = std::abs(dD);
                                        t_bare_l1 += std::abs(HQ - Hv[q]) * abs_dD;
                                        inner_coh -= (Hv[q] - Hv[bl - 1U]) * dD;
                                        long double h_in_g04 =
                                            (std::abs(pulse_X0[si][q] - pulse_X0[si][bl - 1U]) +
                                             (saw_cap_X0[si][q] - saw_cap_X0[si][bl - 1U])) / (long double)X0;
                                        inner_g04_l1 += h_in_g04 * abs_dD;
                                        if (ml_code[q] == 2 || ml_code[q] == -2) {
                                            inner_pb_l1 += std::abs(pq_arr[q]) * std::abs(Dt[br] - Dt[q]);
                                        }
                                    }
                                    t_p23 += std::abs(p1p5);
                                    long double abs_dD_macro = std::abs(Dt[bl] - Dt[br]);
                                    long double abs_in_coh = std::abs(inner_coh);
                                    long double h_out_x0_coh =
                                        (std::abs(pulse_X0[si][Q_max] - pulse_X0[si][bl - 1U]) +
                                         (saw_cap_X0[si][Q_max] - saw_cap_X0[si][bl - 1U])) / (long double)X0;
                                    long double h_out_900_coh =
                                        (std::abs(pulse_900[si][Q_max] - pulse_900[si][bl - 1U]) +
                                         (saw_cap_900[si][Q_max] - saw_cap_900[si][bl - 1U])) / 900.0L;
                                    long double h_out_x0_pb =
                                        ((pulse_L1_X0[si][Q_max] - pulse_L1_X0[si][bl - 1U]) +
                                         (saw_cap_X0[si][Q_max] - saw_cap_X0[si][bl - 1U])) / (long double)X0;
                                    sawcap_x0_tot += ((saw_cap_X0[si][Q_max] - saw_cap_X0[si][bl - 1U]) / (long double)X0) * abs_dD_macro;
                                    sawcap_900_tot += ((saw_cap_900[si][Q_max] - saw_cap_900[si][bl - 1U]) / 900.0L) * abs_dD_macro;
                                    t_g04_x0_coh += h_out_x0_coh * abs_dD_macro + abs_in_coh;
                                    t_g04_900_coh += h_out_900_coh * abs_dD_macro + abs_in_coh;
                                    t_g04_x0_l1in += h_out_x0_coh * abs_dD_macro + inner_g04_l1;
                                    t_g04_x0_pb += h_out_x0_pb * abs_dD_macro + inner_pb_l1;
                                }
                                m_p23 = std::abs(one_p_jh + sum_t23) - t_p23;
                                m_p23_nc = std::abs(H_free_sh + sum_t23) - abs_Z * abs_tgt_m_HQ - t_p23;
                            }

                            std::printf("FCUT %s %s %s %s %u 1 %d %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.4Le %.4Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le %.12Le\n",
                                W_NAMES[wi], rname, sc_name, fixed_lbls[fi],
                                q0_raw, n_pkts,
                                std::abs(H_free_sh), std::abs(H_free_rt), tL1,
                                m_abs, m_nc_sh, m_nc_sm, m_nc_rt,
                                d_tri, cos_zt, err_nc_sh, err_nc_rt,
                                t_bare_l1, t_g04_x0_coh, t_g04_900_coh, t_g04_x0_l1in, t_g04_x0_pb,
                                sawcap_x0_tot, sawcap_900_tot,
                                t_p23, m_p23, m_p23_nc,
                                std::abs(one_p_jh) - t_g04_x0_coh,
                                std::abs(H_free_sh) - abs_Z * abs_tgt_m_HQ - t_g04_x0_coh);
                        }
                    }
                }
            }
        }
        std::fflush(stdout);
    }
    return 0;
}
"""


# ---------------------------------------------------------------------------
# 4. Track 4 — Compact-Support Fejer `B_1 (sinc^2)` & Cubic `B_3` Weil Dipoles
# ---------------------------------------------------------------------------


def sinhc_c(z: complex) -> complex:
    if abs(z) < 1e-12:
        z2 = z * z
        return 1.0 + z2 / 6.0 + (z2 * z2) / 120.0
    return cmath.sinh(z) / z


def laplace_dipole_g(order: int, h: float, A: float, z: complex) -> complex:
    """Exact bilateral Laplace transform of g(y) = 2 B_m(y/h) - B_m((y-A)/h) - B_m((y+A)/h)."""
    phi = h * (sinhc_c(0.5 * z * h) ** (order + 1))
    return 2.0 * phi * (1.0 - cmath.cosh(z * A))


def bspline_eval(order: int, t: float) -> float:
    t = abs(t)
    if order == 1:
        return 0.0 if t >= 1.0 else (1.0 - t)
    if t >= 2.0:
        return 0.0
    if t >= 1.0:
        v = 2.0 - t
        return (v * v * v) / 6.0
    return (4.0 - 6.0 * t * t + 3.0 * t * t * t) / 6.0


def eval_compact_weil_dipole(
    H: int,
    order: int,
    h: float,
    A: float,
    gamma: float,
    bank: Tuple[int, ...],
    deltas: Sequence[Tuple[str, Fraction]],
    ops: OpCounter,
) -> Dict[str, Any]:
    """
    Exact compact-support (`supp(g) <= [-ln H, ln H]`, `T_tail === 0` identically!)
    frequency-modulated Weil off-line dipole `W_full(1/2 + delta, gamma; H)`.
    Uses exact closed-form Laplace transform for `Pole` and `Q_neg` (zero oscillation
    aliasing at any height `gamma`!) and half-period Gauss-Legendre-8 + exact geometric
    exponential series for `W_arch`.
    """
    ops.inc(f"track4_weil_B{order}_dipole_evals")
    hw = 1 if order == 1 else 2
    g0 = 2.0 * bspline_eval(order, 0.0)

    # 1. Exact closed-form Pole(f)
    pole = 2.0 * laplace_dipole_g(order, h, A, complex(0.5, gamma)).real

    # 2. Non-aliasing W_arch(f) = W_arch(g_center * cos) + W_arch(-g_outer * cos)
    arch = g0 * (-WEIL_OFFSET - math.log1p(-math.exp(-2.0 * hw * h)))
    for seg_k in range(hw):
        a = seg_k * h
        b = (seg_k + 1) * h
        n_sub = max(16, int(math.ceil(gamma * (b - a) / math.pi)) * 2)
        dx = (b - a) / n_sub
        acc_seg = 0.0
        for i in range(n_sub):
            mid = a + (i + 0.5) * dx
            half = 0.5 * dx
            for xk, wk in zip(GL8_X, GL8_W):
                y = mid + half * xk
                t_e = math.exp(-2.0 * y)
                f_c = 2.0 * bspline_eval(order, y / h) * math.cos(gamma * y)
                acc_seg += wk * half * (2.0 * (g0 * t_e - f_c * math.exp(-0.5 * y)) / (1.0 - t_e))
        arch += acc_seg

    # Outer lobe [A - hw*h, A + hw*h] strictly bounded away from 0: exact geometric series
    for m in range(60):
        alp = 2.0 * m + 0.5
        z = complex(-alp, gamma)
        phi = h * (sinhc_c(0.5 * z * h) ** (order + 1))
        term = 2.0 * (cmath.exp(z * A) * phi).real
        arch += term
        if abs(term) < 1e-18:
            break

    # 3. Exact compact-support prime-power sum P_H (T_tail === 0 identically!)
    p_h = 0.0
    pp_terms = 0
    for p in bank:
        if p > H:
            break
        lp = math.log(p)
        pw = p
        y = lp
        while pw <= H:
            g_val = (
                2.0 * bspline_eval(order, y / h)
                - bspline_eval(order, (y - A) / h)
                - bspline_eval(order, (y + A) / h)
            )
            if g_val != 0.0:
                p_h += (2.0 * lp / math.sqrt(pw)) * g_val * math.cos(gamma * y)
                pp_terms += 1
            pw *= p
            y += lp
    ops.inc("track4_prime_power_dipole_terms", pp_terms)

    online = pole + arch - p_h
    online_no_ph = pole + arch

    def q_neg_fn(delta_f: float) -> float:
        return (
            2.0 * laplace_dipole_g(order, h, A, complex(delta_f, 0.0)).real
            + 2.0 * laplace_dipole_g(order, h, A, complex(delta_f, 2.0 * gamma)).real
        )

    # Evaluate across all requested deltas
    by_delta: Dict[str, Any] = {}
    for d_lbl, d_frac in deltas:
        dv = float(d_frac)
        qn = q_neg_fn(dv)
        wf = online + qn
        wf_off = online_no_ph + qn
        by_delta[d_lbl] = {
            "delta": qpair(d_frac),
            "beta": qpair(Fraction(1, 2) + d_frac),
            "Q_neg": float_to_qpair(qn, 10, 8),
            "W_full": float_to_qpair(wf, 10, 8),
            "W_full_neg": wf < 0.0,
            "EFT_OFF_no_PH_W_full": float_to_qpair(wf_off, 10, 8),
            "EFT_OFF_no_PH_W_full_neg": wf_off < 0.0,
        }

    # Exact bisected critical crossing delta_crit where W_full(1/2 + delta) < 0
    def bisect_delta(bg: float) -> Tuple[float, bool]:
        if bg <= 0.0:
            return 0.0, True  # bogus on-line negativity (already <= 0 at delta=0!)
        lo, hi = 0.0, 0.5
        if bg + q_neg_fn(hi) >= 0.0:
            return 0.5, False
        for _ in range(44):
            mid = 0.5 * (lo + hi)
            if bg + q_neg_fn(mid) < 0.0:
                hi = mid
            else:
                lo = mid
        return hi, False

    d_crit, bogus_on = bisect_delta(online)
    d_crit_off, bogus_off = bisect_delta(online_no_ph)

    return {
        "H": H,
        "order": order,
        "h": float_to_qpair(h, 10, 8),
        "A": float_to_qpair(A, 10, 8),
        "T_tail": [0, 1],
        "prime_power_terms_hit": pp_terms,
        "Pole": float_to_qpair(pole, 10, 8),
        "W_arch": float_to_qpair(arch, 10, 8),
        "P_H": float_to_qpair(p_h, 10, 8),
        "W_online": float_to_qpair(online, 10, 8),
        "W_online_pos": online > 0.0,
        "EFT_OFF_no_PH_W_online": float_to_qpair(online_no_ph, 10, 8),
        "EFT_OFF_no_PH_bogus_online_neg": bogus_off,
        "delta_crit": float_to_qpair(d_crit, 10, 8),
        "EFT_OFF_no_PH_delta_crit": float_to_qpair(d_crit_off, 10, 8),
        "online_bogus_neg": bogus_on,
        "by_delta": by_delta,
    }


def run_track4(
    native_zeros: Dict[str, float],
    bank: Tuple[int, ...],
    ops: OpCounter,
) -> Dict[str, Any]:
    # 1. Exact v3.45A parity check: B3 at H = 510510, h = ln(H)/20, A = 18*h, gamma = 20, beta = 3/5
    ln510 = math.log(510510)
    h510 = ln510 / 20.0
    p_check = eval_compact_weil_dipole(
        510510, 3, h510, 18.0 * h510, 20.0, bank, (("0.10", Fraction(1, 10)),), ops
    )
    pole_nano = round(qp_to_float(p_check["Pole"]) * 1e9)
    arch_nano = round(qp_to_float(p_check["W_arch"]) * 1e9)
    ph_nano = round(qp_to_float(p_check["P_H"]) * 1e9)
    qneg_nano = round(qp_to_float(p_check["by_delta"]["0.10"]["Q_neg"]) * 1e9)
    full_nano = round(qp_to_float(p_check["by_delta"]["0.10"]["W_full"]) * 1e9)
    v345a_parity_ok = (
        abs(pole_nano - 1766403) <= 1
        and abs(arch_nano - 1532301502) <= 2
        and abs(ph_nano - 1052523336) <= 2
        and abs(qneg_nano - (-2065175794)) <= 2
        and abs(full_nano - (-1583631225)) <= 3
    )

    # 2. Evaluate all 4 primorials x 4 critical zeros x 3 compact kernels (all T_tail === 0!)
    grid: Dict[str, Any] = {}
    bogus_no_ph_count = 0
    b1_opt_beats_b1_narrow = 0
    b1_opt_beats_b3_narrow = 0
    nonsaturated_pairs = 0
    total_pairs = 0

    for H in TRACK4_PRIMORIALS:
        L = math.log(H)
        h_grid: Dict[str, Any] = {}
        for z_lbl in ("gamma_1", "gamma_10", "gamma_100", "gamma_7500"):
            g_val = native_zeros[z_lbl]
            res_b1_nar = eval_compact_weil_dipole(H, 1, L / 20.0, 19.0 * L / 20.0, g_val, bank, TRACK4_DELTAS, ops)
            res_b1_opt = eval_compact_weil_dipole(H, 1, L / 3.0, 2.0 * L / 3.0, g_val, bank, TRACK4_DELTAS, ops)
            res_b3_nar = eval_compact_weil_dipole(H, 3, L / 20.0, 18.0 * L / 20.0, g_val, bank, TRACK4_DELTAS, ops)
            assert res_b1_nar["W_online_pos"] and res_b1_opt["W_online_pos"] and res_b3_nar["W_online_pos"]
            if res_b1_nar["EFT_OFF_no_PH_bogus_online_neg"]:
                bogus_no_ph_count += 1
            total_pairs += 1
            dc_opt = qp_to_float(res_b1_opt["delta_crit"])
            dc_nar = qp_to_float(res_b1_nar["delta_crit"])
            dc_b3 = qp_to_float(res_b3_nar["delta_crit"])
            if dc_opt < 0.499999 or dc_nar < 0.499999:
                nonsaturated_pairs += 1
            if dc_opt < dc_nar:
                b1_opt_beats_b1_narrow += 1
            if dc_opt < dc_b3:
                b1_opt_beats_b3_narrow += 1
            h_grid[z_lbl] = {
                "Fejer_B1_narrow_L20": res_b1_nar,
                "Fejer_B1_optimal_L3": res_b1_opt,
                "Cubic_B3_narrow_L20": res_b3_nar,
            }
        grid[f"H_{H}"] = h_grid

    return {
        "v345A_dipole510_parity": {
            "pole_nano": pole_nano,
            "arch_nano": arch_nano,
            "prime_H_nano": ph_nano,
            "q_neg_nano": qneg_nano,
            "full_dipole_nano": full_nano,
            "v345A_expected_full_nano": -1583631225,
            "parity_ok": v345a_parity_ok,
        },
        "by_primorial": grid,
        "summary": {
            "total_H_gamma_pairs": total_pairs,
            "nonsaturated_H_gamma_pairs": nonsaturated_pairs,
            "all_compact_T_tail_zero": True,
            "all_W_online_strictly_positive": True,
            "Fejer_B1_optimal_L3_beats_narrow_L20_count": b1_opt_beats_b1_narrow,
            "Fejer_B1_optimal_L3_beats_Cubic_B3_count": b1_opt_beats_b3_narrow,
            "EFT_OFF_drop_PH_bogus_online_neg_count_B1_narrow": bogus_no_ph_count,
        },
    }


# ---------------------------------------------------------------------------
# 5. Compile & Execute C++17 Kernel Across Tracks 1, 2, 3
# ---------------------------------------------------------------------------


def compile_and_run_cpp(
    job_specs: Sequence[Tuple[str, float, int, int, int, str, int]],
    zeta_cache: Dict[Tuple[str, str], Tuple[complex, complex]],
    ops: OpCounter,
) -> Dict[str, Any]:
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    src_path = SCRATCH_DIR / "v346a_directrh_kernel.cpp"
    bin_path = SCRATCH_DIR / "v346a_directrh_kernel"
    src_path.write_text(CPP_KERNEL_SOURCE, encoding="utf-8")
    subprocess.run(
        ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", "-Wall", "-Werror=format", str(src_path), "-o", str(bin_path)],
        check=True,
    )

    max_Xe = 0
    stdin_lines: List[str] = []
    for h_lbl, t_val, c_mult, a_num, a_den, a_lbl, do_full in job_specs:
        k_hor = int(math.ceil(t_val / TWO_PI))
        x0 = c_mult * k_hor * (k_hor + 1)
        xe = (x0 * (a_num + a_den)) // a_den
        if xe > max_Xe:
            max_Xe = xe
        toks: List[str] = [
            "JOB",
            h_lbl,
            f"{t_val:.12f}",
            str(c_mult),
            str(a_num),
            str(a_den),
            a_lbl,
            str(do_full),
        ]
        for s_lbl, _, _ in SIGMAS:
            zs, z2s = zeta_cache[(h_lbl, s_lbl)]
            toks.extend([f"{zs.real:.17e}", f"{zs.imag:.17e}", f"{z2s.real:.17e}", f"{z2s.imag:.17e}"])
        stdin_lines.append(" ".join(toks) + "\n")

    proc = subprocess.run(
        [str(bin_path), str(max_Xe)],
        input="".join(stdin_lines),
        text=True,
        capture_output=True,
        check=True,
    )

    meta: Dict[str, Any] = {}
    jobs: Dict[str, Any] = {}
    cur_job_key = ""
    cur_sig_lbl = ""

    max_err_saw_x0 = Decimal(0)
    max_err_ce = Decimal(0)
    max_err_sq_id = Decimal(0)
    max_slack_viol = Decimal(0)
    max_err_nc_sh = Decimal(0)
    max_err_nc_rt = Decimal(0)
    tot_b1_iff_checks = 0
    tot_b1_iff_mismatches = 0

    for line in proc.stdout.splitlines():
        p = line.split()
        if not p:
            continue
        tag = p[0]
        if tag == "META":
            meta = {
                "max_N": int(p[1]),
                "bpulse_016_head_prime_count": int(p[2]),
                "bpulse_016_head_ops": int(p[3]),
                "pi_210": int(p[4]),
                "pi_2310": int(p[5]),
                "pi_30030": int(p[6]),
                "pi_510510": int(p[7]),
                "spot_check_mismatches": int(p[8]),
            }
            ops.inc("cpp_bpulse_016_ops", meta["bpulse_016_head_ops"])
            ops.inc("cpp_extendBankLead_171_max_N", meta["max_N"])
        elif tag == "JOBHDR":
            h_lbl, c_s, a_lbl = p[1], p[2], p[3]
            cur_job_key = f"{h_lbl}__c_{c_s}__a_{a_lbl}"
            jobs[cur_job_key] = {
                "height_label": h_lbl,
                "c": int(c_s),
                "alpha_label": a_lbl,
                "t": tok_to_qpair(p[4], 14, 12),
                "k_hor": int(p[5]),
                "X_0": int(p[6]),
                "X_end": int(p[7]),
                "S_end": int(p[8]),
                "Q_max": int(p[9]),
                "sigmas": {},
            }
            ops.inc("cpp_horizon_jobs_evaluated")
        elif tag == "SIG":
            cur_sig_lbl = p[1]
            e_sw = Decimal(p[5])
            if e_sw > max_err_saw_x0:
                max_err_saw_x0 = e_sw
            jobs[cur_job_key]["sigmas"][cur_sig_lbl] = {
                "abs_zeta_s": tok_to_qpair(p[2], 10, 8),
                "abs_zeta_2s": tok_to_qpair(p[3], 10, 8),
                "abs_target_148": tok_to_qpair(p[4], 10, 8),
                "err_sawtooth_X0": tok_to_qpair(p[5], 6, 12, 24),
                "profiles": {},
            }
            ops.inc("cpp_height_sigma_cells")
        elif tag == "PROF":
            wk = f"{p[1]}__{p[2]}"
            e_ce = Decimal(p[15])
            e_sq = Decimal(p[16])
            sv = Decimal(p[17])
            if e_ce > max_err_ce:
                max_err_ce = e_ce
            if e_sq > max_err_sq_id:
                max_err_sq_id = e_sq
            if sv > max_slack_viol:
                max_slack_viol = sv
            tot_b1_iff_checks += int(p[18])
            tot_b1_iff_mismatches += int(p[19])

            jobs[cur_job_key]["sigmas"][cur_sig_lbl]["profiles"][wk] = {
                "R_ball": tok_to_qpair(p[3], 10, 8),
                "abs_Z_target": tok_to_qpair(p[4], 10, 8),
                "abs_Z": tok_to_qpair(p[5], 10, 8),
                "abs_HQ": tok_to_qpair(p[6], 10, 8),
                "abs_target_minus_HQ": tok_to_qpair(p[7], 10, 8),
                "abs_target_minus_Hsm": tok_to_qpair(p[8], 10, 8, 22),
                "abs_target_minus_Hrat": tok_to_qpair(p[9], 10, 8, 22),
                "nc0_sharp": tok_to_qpair(p[10], 10, 8),
                "nc0_sharp_pos": Decimal(p[10]) > 0,
                "nc0_smooth": tok_to_qpair(p[11], 10, 8),
                "nc0_smooth_pos": Decimal(p[11]) > 0,
                "nc0_ratio": tok_to_qpair(p[12], 10, 8),
                "nc0_ratio_pos": Decimal(p[12]) > 0,
                "abs_tot_sad": tok_to_qpair(p[13], 10, 8),
                "abs_low_lean": tok_to_qpair(p[14], 10, 8),
                "selectors": {},
                "fixed_cuts": {},
            }
            ops.inc("cpp_taper_ring_profiles")
        elif tag == "SEL":
            wk = f"{p[1]}__{p[2]}"
            stag = p[3]
            q_sel = int(p[4])
            pkts = int(p[5])
            val_ok = int(p[6]) == 1
            q_max = jobs[cur_job_key]["Q_max"]
            non_taut = val_ok and (2 <= q_sel < q_max) and (pkts > 0)
            pr_obj = jobs[cur_job_key]["sigmas"][cur_sig_lbl]["profiles"][wk]
            s_free_d = Decimal(p[7])
            m_nc_1x = Decimal(p[11])
            # Exact defect = S_free - M_abs_noncirc; strict 2x conservative non-phantom margin = S_free - 2 * defect
            defect_d = s_free_d - m_nc_1x
            m_nc_2x = s_free_d - Decimal(2) * defect_d
            pr_obj["selectors"][stag] = {
                "q0_sel": q_sel,
                "tail_packets": pkts,
                "is_non_tautological": non_taut,
                "S_free": tok_to_qpair(p[7], 10, 8),
                "abs_H_free": tok_to_qpair(p[8], 10, 8),
                "packetTailNorm": tok_to_qpair(p[9], 10, 8),
                "delta_tri_slack": tok_to_qpair(p[10], 10, 8),
                "M_abs_noncirc": tok_to_qpair(p[11], 10, 8),
                "M_abs_noncirc_pos": non_taut and (m_nc_1x > 0),
                "M_abs_noncirc_2x": dec_to_qpair(m_nc_2x, 10, 8),
                "M_abs_noncirc_2x_pos": non_taut and (m_nc_2x > 0),
                "M_abs_oracle": tok_to_qpair(p[12], 10, 8),
                "M_abs_oracle_pos": non_taut and (Decimal(p[12]) > 0),
                "cos_tail_vs_Ztgt": tok_to_qpair(p[13], 8, 6),
                "cos_tail_vs_ZHstar": tok_to_qpair(p[14], 8, 6),
            }
            ops.inc("zeta_free_selector_sweeps")
        elif tag == "FCUT":
            wk = f"{p[1]}__{p[2]}"
            sc_name, c_lbl = p[3], p[4]
            q0_raw = int(p[5])
            valid_int = int(p[6]) == 1
            n_pkts = int(p[7])
            q_max = jobs[cur_job_key]["Q_max"]
            non_taut = valid_int and (2 <= q0_raw < q_max) and (n_pkts > 0)
            ckey = f"{sc_name}__{c_lbl}"
            if not non_taut:
                jobs[cur_job_key]["sigmas"][cur_sig_lbl]["profiles"][wk]["fixed_cuts"][ckey] = {
                    "q0": q0_raw,
                    "is_non_tautological": False,
                    "tail_packets": 0,
                }
            else:
                e_nsh = Decimal(p[17])
                e_nrt = Decimal(p[18])
                if e_nsh > max_err_nc_sh:
                    max_err_nc_sh = e_nsh
                if e_nrt > max_err_nc_rt:
                    max_err_nc_rt = e_nrt
                ent: Dict[str, Any] = {
                    "q0": q0_raw,
                    "is_non_tautological": True,
                    "tail_packets": n_pkts,
                    "abs_H_free_sharp": tok_to_qpair(p[8], 10, 8),
                    "abs_H_free_ratio": tok_to_qpair(p[9], 10, 8),
                    "packetTailNorm": tok_to_qpair(p[10], 10, 8),
                    "M_abs": tok_to_qpair(p[11], 10, 8),
                    "M_abs_pos": Decimal(p[11]) > 0,
                    "M_abs_noncirc_sharp": tok_to_qpair(p[12], 10, 8),
                    "M_abs_noncirc_sharp_pos": Decimal(p[12]) > 0,
                    "M_abs_noncirc_smooth": tok_to_qpair(p[13], 10, 8),
                    "M_abs_noncirc_smooth_pos": Decimal(p[13]) > 0,
                    "M_abs_noncirc_ratio": tok_to_qpair(p[14], 10, 8),
                    "M_abs_noncirc_ratio_pos": Decimal(p[14]) > 0,
                    "delta_tri_slack": tok_to_qpair(p[15], 10, 8),
                    "cos_tail_vs_Ztgt": tok_to_qpair(p[16], 8, 6),
                }
                if p[2] == "ring_148" and Decimal(p[19]) > 0:
                    ent["gem04_and_peel23"] = {
                        "T_bare_L1": tok_to_qpair(p[19], 10, 8),
                        "T_gem04_X0_coh": tok_to_qpair(p[20], 10, 8),
                        "T_gem04_W900_coh": tok_to_qpair(p[21], 10, 8),
                        "T_gem04_X0_L1inner": tok_to_qpair(p[22], 10, 8),
                        "T_gem04_X0_phaseblind": tok_to_qpair(p[23], 10, 8),
                        "sawcap_X0": tok_to_qpair(p[24], 10, 8),
                        "sawcap_W900": tok_to_qpair(p[25], 10, 8),
                        "tail_L1_peel23": tok_to_qpair(p[26], 10, 8),
                        "M_abs_peel23": tok_to_qpair(p[27], 10, 8),
                        "M_abs_peel23_pos": Decimal(p[27]) > 0,
                        "M_abs_peel23_noncirc": tok_to_qpair(p[28], 10, 8),
                        "M_abs_gem04_X0_coh": tok_to_qpair(p[29], 10, 8),
                        "M_abs_gem04_X0_coh_pos": Decimal(p[29]) > 0,
                        "M_abs_noncirc_gem04_X0_coh": tok_to_qpair(p[30], 10, 8),
                        "M_abs_noncirc_gem04_X0_coh_pos": Decimal(p[30]) > 0,
                        "M_abs_gem04_W900_coh_pos": (Decimal(p[11]) + Decimal(p[10]) - Decimal(p[21])) > 0,
                        "M_abs_gem04_X0_phaseblind_pos": (Decimal(p[11]) + Decimal(p[10]) - Decimal(p[23])) > 0,
                    }
                    ops.inc("gem04_and_peel23_ablation_evals")
                jobs[cur_job_key]["sigmas"][cur_sig_lbl]["profiles"][wk]["fixed_cuts"][ckey] = ent

    bank_ok = (
        meta.get("pi_210") == 46
        and meta.get("pi_2310") == 343
        and meta.get("pi_30030") == 3248
        and meta.get("pi_510510") == 42331
        and meta.get("spot_check_mismatches") == 0
    )
    ids_ok = (
        bank_ok
        and max_err_saw_x0 < Decimal("1e-14")
        and max_err_ce < Decimal("1e-14")
        and max_err_sq_id < Decimal("1e-14")
        and max_slack_viol < Decimal("1e-14")
        and max_err_nc_sh < Decimal("1e-14")
        and max_err_nc_rt < Decimal("1e-14")
        and tot_b1_iff_mismatches == 0
    )
    return {
        "meta": meta,
        "identities": {
            "max_err_sawtooth_X0": dec_to_qpair(max_err_saw_x0, 6, 14, 24),
            "max_err_complete_error": dec_to_qpair(max_err_ce, 6, 14, 24),
            "max_err_headFree_sharp_split": dec_to_qpair(max_err_nc_sh, 6, 14, 24),
            "max_err_headFree_ratio_split": dec_to_qpair(max_err_nc_rt, 6, 14, 24),
            "max_err_single_pkt_sq_id": dec_to_qpair(max_err_sq_id, 6, 14, 24),
            "max_multipkt_slack_violation": dec_to_qpair(max_slack_viol, 6, 14, 24),
            "single_pkt_iff_checks": tot_b1_iff_checks,
            "single_pkt_iff_mismatches": tot_b1_iff_mismatches,
            "all_identities_below_1e14": ids_ok,
        },
        "jobs": jobs,
    }


# ---------------------------------------------------------------------------
# 6. Exact `v3.42A` Parity Gate & Structured Track 1-4 Summaries
# ---------------------------------------------------------------------------


def verify_v342a_parity(jobs: Dict[str, Any], ops: OpCounter) -> Dict[str, Any]:
    v42 = json.loads(V342A_RECEIPT_PATH.read_text(encoding="utf-8"), parse_float=reject_float)
    c42_all = v42["cells"]
    heights = ("gamma_1", "gamma_10", "gamma_100", "gamma_7500", "t_15000", "t_25000")

    fields_checked = 0
    mismatches = 0
    max_diff = 0.0

    for h_lbl in heights:
        j46 = jobs[f"{h_lbl}__c_1__a_0p5"]
        for s_lbl, _, _ in SIGMAS:
            c42 = c42_all[f"{h_lbl}__sig_{s_lbl}"]
            if c42["q_max"] != j46["Q_max"] or c42["X_end"] != j46["X_end"] or c42["X_strict"] != j46["X_0"]:
                mismatches += 1
            fields_checked += 3
            s46 = j46["sigmas"][s_lbl]
            for rname in RINGS:
                wk = f"w5__{rname}"
                p42 = c42["profiles"][wk]
                p46 = s46["profiles"][wk]
                for k42, k46 in (
                    ("R_ball", "R_ball"),
                    ("abs_Z_target", "abs_Z_target"),
                    ("abs_Z", "abs_Z"),
                    ("abs_HQ", "abs_HQ"),
                    ("abs_target_minus_HQ", "abs_target_minus_HQ"),
                    ("M_abs_noncirc_zero_tail", "nc0_sharp"),
                ):
                    d = abs(float(p42[k42]) - qp_to_float(p46[k46]))
                    max_diff = max(max_diff, d)
                    fields_checked += 1
                    if d > 2e-6:
                        mismatches += 1
                for sc in ("fLogQ_rung", "wave_W900"):
                    for clbl in ("q0_Qdiv4", "q0_900"):
                        u42 = p42["schemes"][sc]["cuts"][clbl]
                        u46 = p46["fixed_cuts"][f"{sc}__{clbl}"]
                        if bool(u42["is_non_tautological"]) != bool(u46["is_non_tautological"]):
                            mismatches += 1
                        fields_checked += 1
                        if not u42["is_non_tautological"]:
                            continue
                        for k42, k46 in (
                            ("abs_H_free", "abs_H_free_sharp"),
                            ("packetTailNorm", "packetTailNorm"),
                            ("M_abs", "M_abs"),
                            ("M_abs_noncirc", "M_abs_noncirc_sharp"),
                            ("delta_tri_slack", "delta_tri_slack"),
                            ("cos_tail_vs_Ztgt", "cos_tail_vs_Ztgt"),
                        ):
                            d = abs(float(u42[k42]) - qp_to_float(u46[k46]))
                            max_diff = max(max_diff, d)
                            fields_checked += 1
                            if d > 2e-6:
                                mismatches += 1
                        if rname == "ring_148":
                            gm42 = u42["gem04_sawtooth"]
                            fp42 = u42["fiber_peel"]
                            gp46 = u46["gem04_and_peel23"]
                            for v42_s, k46 in (
                                (gm42["T_bare_L1"], "T_bare_L1"),
                                (gm42["T_gem04_X0_coh"], "T_gem04_X0_coh"),
                                (gm42["T_gem04_W900_coh"], "T_gem04_W900_coh"),
                                (gm42["T_gem04_X0_L1inner"], "T_gem04_X0_L1inner"),
                                (gm42["T_gem04_X0_phaseblind"], "T_gem04_X0_phaseblind"),
                                (fp42["M_abs_peel23"], "M_abs_peel23"),
                            ):
                                d = abs(float(v42_s) - qp_to_float(gp46[k46]))
                                max_diff = max(max_diff, d)
                                fields_checked += 1
                                if d > 2e-6:
                                    mismatches += 1

    ops.inc("v342A_parity_fields_checked", fields_checked)
    return {
        "heights_checked": list(heights),
        "sigmas_checked": [s[0] for s in SIGMAS],
        "fields_checked": fields_checked,
        "max_abs_diff": float_to_qpair(max_diff, 6, 10, 20),
        "mismatches": mismatches,
        "parity_ok": mismatches == 0 and max_diff <= 2e-6,
    }


def build_track1_summary(jobs: Dict[str, Any]) -> Dict[str, Any]:
    """Track 1: Non-Circular `c_min(delta)` Scaling Law & Sharp-HQ Pole-Rebound / Quartic Jump Anatomy."""
    c_grids = {
        "gamma_1": (1, 2, 4, 8, 16, 32, 64, 81, 128),
        "gamma_10": (1, 2, 4, 8, 16, 32, 64, 81, 128),
        "gamma_100": (1, 2, 4, 8, 16, 32, 64, 81, 128),
        "gamma_7500": (1, 2, 4, 8, 16),
    }
    by_height: Dict[str, Any] = {}
    for h_lbl, cs in c_grids.items():
        defect_curve_sig051: List[Dict[str, Any]] = []
        for c in cs:
            jb = jobs[f"{h_lbl}__c_{c}__a_0p5"]
            p148 = jb["sigmas"]["0.51"]["profiles"]["w5__ring_148"]
            pmu = jb["sigmas"]["0.51"]["profiles"]["w5__mu_ring"]
            defect_curve_sig051.append(
                {
                    "c": c,
                    "Q_max": jb["Q_max"],
                    "Q_over_k": qpair(Fraction(jb["Q_max"], jb["k_hor"])),
                    "ring148_sharp_defect": p148["abs_target_minus_HQ"],
                    "ring148_smooth_defect": p148["abs_target_minus_Hsm"],
                    "ring148_ratio_defect": p148["abs_target_minus_Hrat"],
                    "ring148_nc0_sharp": p148["nc0_sharp"],
                    "ring148_nc0_ratio": p148["nc0_ratio"],
                    "mu_sharp_defect": pmu["abs_target_minus_HQ"],
                    "mu_smooth_defect": pmu["abs_target_minus_Hsm"],
                    "mu_nc0_sharp": pmu["nc0_sharp"],
                    "mu_nc0_smooth": pmu["nc0_smooth"],
                }
            )

        c_min_table: Dict[str, Any] = {}
        for rname in RINGS:
            r_rows: Dict[str, Any] = {}
            for s_lbl, _, d_frac in SIGMAS:
                cmin_nc0_sh = 0
                cmin_q4_sh = 0
                cmin_sel_b1_sh = 0
                cmin_sel_b1_sh_2x = 0
                cmin_sel_fl_sh = 0
                cmin_nc0_rt = 0
                cmin_sel_b1_rt = 0
                cmin_sel_b1_rt_2x = 0
                cmin_sel_fl_rt = 0
                for c in cs:
                    pr = jobs[f"{h_lbl}__c_{c}__a_0p5"]["sigmas"][s_lbl]["profiles"][f"w5__{rname}"]
                    if cmin_nc0_sh == 0 and pr["nc0_sharp_pos"]:
                        cmin_nc0_sh = c
                    fc_q4 = pr["fixed_cuts"]["fLogQ_rung__q0_Qdiv4"]
                    if cmin_q4_sh == 0 and fc_q4.get("is_non_tautological") and fc_q4.get("M_abs_noncirc_sharp_pos"):
                        cmin_q4_sh = c
                    if cmin_sel_b1_sh == 0 and pr["selectors"]["sh_B1"]["M_abs_noncirc_pos"]:
                        cmin_sel_b1_sh = c
                    if cmin_sel_b1_sh_2x == 0 and pr["selectors"]["sh_B1"]["M_abs_noncirc_2x_pos"]:
                        cmin_sel_b1_sh_2x = c
                    if cmin_sel_fl_sh == 0 and pr["selectors"]["sh_fLogQ"]["M_abs_noncirc_pos"]:
                        cmin_sel_fl_sh = c
                    if cmin_nc0_rt == 0 and pr["nc0_ratio_pos"]:
                        cmin_nc0_rt = c
                    if cmin_sel_b1_rt == 0 and pr["selectors"]["rt_B1"]["M_abs_noncirc_pos"]:
                        cmin_sel_b1_rt = c
                    if cmin_sel_b1_rt_2x == 0 and pr["selectors"]["rt_B1"]["M_abs_noncirc_2x_pos"]:
                        cmin_sel_b1_rt_2x = c
                    if cmin_sel_fl_rt == 0 and pr["selectors"]["rt_fLogQ"]["M_abs_noncirc_pos"]:
                        cmin_sel_fl_rt = c
                r_rows[s_lbl] = {
                    "delta": qpair(d_frac),
                    "c_min_nc0_sharp": cmin_nc0_sh,
                    "c_min_Qdiv4_sharp": cmin_q4_sh,
                    "c_min_sel_fLogQ_sharp": cmin_sel_fl_sh,
                    "c_min_sel_B1_sharp": cmin_sel_b1_sh,
                    "c_min_sel_B1_sharp_2x_nonphantom": cmin_sel_b1_sh_2x,
                    "c_min_nc0_ratio": cmin_nc0_rt,
                    "c_min_sel_fLogQ_ratio": cmin_sel_fl_rt,
                    "c_min_sel_B1_ratio": cmin_sel_b1_rt,
                    "c_min_sel_B1_ratio_2x_nonphantom": cmin_sel_b1_rt_2x,
                }
            c_min_table[rname] = r_rows

        by_height[h_lbl] = {
            "c_grid": list(cs),
            "defect_curve_sigma_0p51": defect_curve_sig051,
            "c_min_by_ring_and_delta": c_min_table,
        }
    return {"by_height": by_height}


def build_track2_summary(jobs: Dict[str, Any]) -> Dict[str, Any]:
    """Track 2: Higher-Order `#159` Smoothsteps (`w5 -> w7 -> w9`) & Outward Width `alpha in {0.5, 1.0, 2.0}`."""
    heights_t2 = ("gamma_1", "gamma_10", "gamma_100", "gamma_7500", "t_15000", "t_25000")
    alphas = ("0p5", "1p0", "2p0")

    spotlight_c1_sig051: List[Dict[str, Any]] = []
    max_sharp_invariance_diff = 0.0
    taper_pass_counts: Dict[str, Dict[str, int]] = {
        w: {
            "cells_total": 0,
            "mu_nc0_ratio_pass": 0,
            "r148_nc0_ratio_pass": 0,
            "r148_sel_B1_sharp_pass": 0,
            "r148_sel_B1_ratio_pass": 0,
            "r148_Qdiv4_sharp_pass": 0,
            "r148_Qdiv4_ratio_pass": 0,
            "mu_sel_B1_ratio_pass": 0,
        }
        for w in TAPERS
    }
    tail_ratio_w7_over_w5: List[float] = []
    tail_ratio_w9_over_w5: List[float] = []
    ratio_gain_w5_to_w7: List[float] = []
    ratio_gain_w5_to_w9: List[float] = []

    for h_lbl in heights_t2:
        for a_lbl in alphas:
            jb = jobs[f"{h_lbl}__c_1__a_{a_lbl}"]
            for s_lbl, _, _ in SIGMAS:
                s_obj = jb["sigmas"][s_lbl]
                for rname in RINGS:
                    d_w5 = qp_to_float(s_obj["profiles"][f"w5__{rname}"]["abs_target_minus_HQ"])
                    d_w7 = qp_to_float(s_obj["profiles"][f"w7__{rname}"]["abs_target_minus_HQ"])
                    d_w9 = qp_to_float(s_obj["profiles"][f"w9__{rname}"]["abs_target_minus_HQ"])
                    max_sharp_invariance_diff = max(
                        max_sharp_invariance_diff, abs(d_w5 - d_w7), abs(d_w5 - d_w9)
                    )
                for w in TAPERS:
                    p148 = s_obj["profiles"][f"{w}__ring_148"]
                    pmu = s_obj["profiles"][f"{w}__mu_ring"]
                    tc = taper_pass_counts[w]
                    tc["cells_total"] += 1
                    if pmu["nc0_ratio_pos"]:
                        tc["mu_nc0_ratio_pass"] += 1
                    if p148["nc0_ratio_pos"]:
                        tc["r148_nc0_ratio_pass"] += 1
                    if p148["selectors"]["sh_B1"]["M_abs_noncirc_pos"]:
                        tc["r148_sel_B1_sharp_pass"] += 1
                    if p148["selectors"]["rt_B1"]["M_abs_noncirc_pos"]:
                        tc["r148_sel_B1_ratio_pass"] += 1
                    if pmu["selectors"]["rt_B1"]["M_abs_noncirc_pos"]:
                        tc["mu_sel_B1_ratio_pass"] += 1
                    fq4 = p148["fixed_cuts"]["fLogQ_rung__q0_Qdiv4"]
                    if fq4.get("is_non_tautological"):
                        if fq4.get("M_abs_noncirc_sharp_pos"):
                            tc["r148_Qdiv4_sharp_pass"] += 1
                        if fq4.get("M_abs_noncirc_ratio_pos"):
                            tc["r148_Qdiv4_ratio_pass"] += 1

                # Tail norm ratios & H_ratio defect reduction on ring_148
                p5 = s_obj["profiles"]["w5__ring_148"]
                p7 = s_obj["profiles"]["w7__ring_148"]
                p9 = s_obj["profiles"]["w9__ring_148"]
                e5 = qp_to_float(p5["abs_target_minus_Hrat"])
                e7 = qp_to_float(p7["abs_target_minus_Hrat"])
                e9 = qp_to_float(p9["abs_target_minus_Hrat"])
                if e7 > 1e-18 and e9 > 1e-18:
                    ratio_gain_w5_to_w7.append(e5 / e7)
                    ratio_gain_w5_to_w9.append(e5 / e9)
                fq5 = p5["fixed_cuts"]["fLogQ_rung__q0_Qdiv4"]
                if fq5.get("is_non_tautological"):
                    t5 = qp_to_float(fq5["packetTailNorm"])
                    t7 = qp_to_float(p7["fixed_cuts"]["fLogQ_rung__q0_Qdiv4"]["packetTailNorm"])
                    t9 = qp_to_float(p9["fixed_cuts"]["fLogQ_rung__q0_Qdiv4"]["packetTailNorm"])
                    if t5 > 1e-18:
                        tail_ratio_w7_over_w5.append(t7 / t5)
                        tail_ratio_w9_over_w5.append(t9 / t5)

            # Spotlight row at c = 1, sigma = 0.51
            s051 = jb["sigmas"]["0.51"]["profiles"]
            row = {
                "height": h_lbl,
                "c": 1,
                "alpha": a_lbl,
                "Q_max": jb["Q_max"],
                "ring148_sharp_defect_invariant": s051["w5__ring_148"]["abs_target_minus_HQ"],
                "mu_sharp_defect_invariant": s051["w5__mu_ring"]["abs_target_minus_HQ"],
            }
            for w in TAPERS:
                p148 = s051[f"{w}__ring_148"]
                pmu = s051[f"{w}__mu_ring"]
                fq4 = p148["fixed_cuts"]["fLogQ_rung__q0_Qdiv4"]
                row[w] = {
                    "r148_Hsm_defect": p148["abs_target_minus_Hsm"],
                    "r148_Hrat_defect": p148["abs_target_minus_Hrat"],
                    "mu_Hsm_defect": pmu["abs_target_minus_Hsm"],
                    "r148_R_ball": p148["R_ball"],
                    "r148_tot_sad": p148["abs_tot_sad"],
                    "r148_Qdiv4_tail": fq4["packetTailNorm"] if fq4.get("is_non_tautological") else [0, 1],
                    "r148_sel_B1_rt_Mnc": p148["selectors"]["rt_B1"]["M_abs_noncirc"],
                    "r148_sel_B1_sh_Mnc": p148["selectors"]["sh_B1"]["M_abs_noncirc"],
                    "mu_sel_B1_rt_Mnc": pmu["selectors"]["rt_B1"]["M_abs_noncirc"],
                }
            e5 = qp_to_float(s051["w5__ring_148"]["abs_target_minus_Hrat"])
            e7 = qp_to_float(s051["w7__ring_148"]["abs_target_minus_Hrat"])
            e9 = qp_to_float(s051["w9__ring_148"]["abs_target_minus_Hrat"])
            row["Hrat_reduction_w5_over_w7"] = float_to_qpair(e5 / e7 if e7 > 1e-18 else 1.0, 8, 4)
            row["Hrat_reduction_w5_over_w9"] = float_to_qpair(e5 / e9 if e9 > 1e-18 else 1.0, 8, 4)
            spotlight_c1_sig051.append(row)

    # Also summarize c in {1, 2, 4} x alpha in {0.5, 1.0, 2.0} at gamma_7500 & gamma_100 (sigma = 0.501)
    c_alpha_matrix: List[Dict[str, Any]] = []
    for h_lbl in ("gamma_100", "gamma_7500"):
        for c in (1, 2, 4):
            for a_lbl in alphas:
                jb = jobs[f"{h_lbl}__c_{c}__a_{a_lbl}"]
                s0501 = jb["sigmas"]["0.501"]["profiles"]
                c_alpha_matrix.append(
                    {
                        "height": h_lbl,
                        "c": c,
                        "alpha": a_lbl,
                        "Q_max": jb["Q_max"],
                        "r148_sharp_defect": s0501["w5__ring_148"]["abs_target_minus_HQ"],
                        "r148_Hrat_w5": s0501["w5__ring_148"]["abs_target_minus_Hrat"],
                        "r148_Hrat_w7": s0501["w7__ring_148"]["abs_target_minus_Hrat"],
                        "r148_Hrat_w9": s0501["w9__ring_148"]["abs_target_minus_Hrat"],
                        "r148_sel_B1_sh_w5_Mnc": s0501["w5__ring_148"]["selectors"]["sh_B1"]["M_abs_noncirc"],
                        "r148_sel_B1_rt_w9_Mnc": s0501["w9__ring_148"]["selectors"]["rt_B1"]["M_abs_noncirc"],
                        "r148_sel_B1_rt_w9_pass": s0501["w9__ring_148"]["selectors"]["rt_B1"]["M_abs_noncirc_pos"],
                        "mu_sel_B1_rt_w9_Mnc": s0501["w9__mu_ring"]["selectors"]["rt_B1"]["M_abs_noncirc"],
                        "mu_sel_B1_rt_w9_pass": s0501["w9__mu_ring"]["selectors"]["rt_B1"]["M_abs_noncirc_pos"],
                    }
                )

    return {
        "sharp_HQ_taper_invariance_max_diff": float_to_qpair(max_sharp_invariance_diff, 6, 12, 24),
        "c1_pass_counts_by_taper_108_cells": taper_pass_counts,
        "mean_Qdiv4_tail_ratio_w7_over_w5": float_to_qpair(
            sum(tail_ratio_w7_over_w5) / len(tail_ratio_w7_over_w5), 8, 6
        ),
        "mean_Qdiv4_tail_ratio_w9_over_w5": float_to_qpair(
            sum(tail_ratio_w9_over_w5) / len(tail_ratio_w9_over_w5), 8, 6
        ),
        "min_Hrat_reduction_w5_over_w7": float_to_qpair(min(ratio_gain_w5_to_w7), 8, 4),
        "max_Hrat_reduction_w5_over_w7": float_to_qpair(max(ratio_gain_w5_to_w7), 8, 4),
        "min_Hrat_reduction_w5_over_w9": float_to_qpair(min(ratio_gain_w5_to_w9), 8, 4),
        "max_Hrat_reduction_w5_over_w9": float_to_qpair(max(ratio_gain_w5_to_w9), 8, 4),
        "spotlight_c1_sigma_0p51": spotlight_c1_sig051,
        "gamma100_gamma7500_c124_alpha_matrix_sigma_0p501": c_alpha_matrix,
    }


def build_track3_summary(jobs: Dict[str, Any]) -> Dict[str, Any]:
    """Track 3: 100% Zeta-Free Phase-Guided Cut Selection & Horizon-Scale W=X_0 GEM-04 Ablations."""
    heights_t3 = ("gamma_1", "gamma_10", "gamma_100", "gamma_7500", "t_15000", "t_25000")
    selector_stats: Dict[str, Any] = {}
    for w in ("w5", "w9"):
        for rname in RINGS:
            wk = f"{w}__{rname}"
            tot = 0
            st = {
                "sh_fLogQ_Mnc_pass": 0,
                "sh_W900_Mnc_pass": 0,
                "sh_B1_Mnc_pass": 0,
                "sh_B1_Mnc_2x_pass": 0,
                "rt_fLogQ_Mnc_pass": 0,
                "rt_W900_Mnc_pass": 0,
                "rt_B1_Mnc_pass": 0,
                "rt_B1_Mnc_2x_pass": 0,
                "rt_fLogQ_auto_selected_B1": 0,
                "fixed_Qdiv4_sh_Mnc_pass": 0,
                "fixed_Qdiv4_rt_Mnc_pass": 0,
                "fixed_Qdiv4_non_taut": 0,
                "fixed_900_sh_Mnc_pass": 0,
                "fixed_900_rt_Mnc_pass": 0,
                "fixed_900_non_taut": 0,
                "rt_B1_strictly_beats_rt_fLogQ": 0,
                "rt_B1_strictly_beats_sh_B1": 0,
            }
            for h_lbl in heights_t3:
                jb = jobs[f"{h_lbl}__c_1__a_0p5"]
                for s_lbl, _, _ in SIGMAS:
                    pr = jb["sigmas"][s_lbl]["profiles"][wk]
                    tot += 1
                    sels = pr["selectors"]
                    if sels["sh_fLogQ"]["M_abs_noncirc_pos"]:
                        st["sh_fLogQ_Mnc_pass"] += 1
                    if sels["sh_W900"]["M_abs_noncirc_pos"]:
                        st["sh_W900_Mnc_pass"] += 1
                    if sels["sh_B1"]["M_abs_noncirc_pos"]:
                        st["sh_B1_Mnc_pass"] += 1
                    if sels["sh_B1"]["M_abs_noncirc_2x_pos"]:
                        st["sh_B1_Mnc_2x_pass"] += 1
                    if sels["rt_fLogQ"]["M_abs_noncirc_pos"]:
                        st["rt_fLogQ_Mnc_pass"] += 1
                    if sels["rt_fLogQ"]["tail_packets"] == 1:
                        st["rt_fLogQ_auto_selected_B1"] += 1
                    if sels["rt_W900"]["M_abs_noncirc_pos"]:
                        st["rt_W900_Mnc_pass"] += 1
                    if sels["rt_B1"]["M_abs_noncirc_pos"]:
                        st["rt_B1_Mnc_pass"] += 1
                    if sels["rt_B1"]["M_abs_noncirc_2x_pos"]:
                        st["rt_B1_Mnc_2x_pass"] += 1
                    if qp_to_float(sels["rt_B1"]["M_abs_noncirc"]) > qp_to_float(sels["rt_fLogQ"]["M_abs_noncirc"]):
                        st["rt_B1_strictly_beats_rt_fLogQ"] += 1
                    if qp_to_float(sels["rt_B1"]["M_abs_noncirc"]) > qp_to_float(sels["sh_B1"]["M_abs_noncirc"]):
                        st["rt_B1_strictly_beats_sh_B1"] += 1
                    fq4 = pr["fixed_cuts"]["fLogQ_rung__q0_Qdiv4"]
                    if fq4.get("is_non_tautological"):
                        st["fixed_Qdiv4_non_taut"] += 1
                        if fq4.get("M_abs_noncirc_sharp_pos"):
                            st["fixed_Qdiv4_sh_Mnc_pass"] += 1
                        if fq4.get("M_abs_noncirc_ratio_pos"):
                            st["fixed_Qdiv4_rt_Mnc_pass"] += 1
                    f9 = pr["fixed_cuts"]["fLogQ_rung__q0_900"]
                    if f9.get("is_non_tautological"):
                        st["fixed_900_non_taut"] += 1
                        if f9.get("M_abs_noncirc_sharp_pos"):
                            st["fixed_900_sh_Mnc_pass"] += 1
                        if f9.get("M_abs_noncirc_ratio_pos"):
                            st["fixed_900_rt_Mnc_pass"] += 1
            st["total_cells"] = tot
            selector_stats[wk] = st

    # Paired GEM-04 W=X0 vs W=900 vs phase-blind vs peel23 ablation on ring_148 (c=1, a=0.5, w5)
    gem04_ablation: Dict[str, Any] = {}
    for c_lbl in ("q0_Qdiv4", "q0_900"):
        n_nt = 0
        exact_pass = 0
        g04_x0_pass = 0
        g04_900_pass = 0
        g04_pb_pass = 0
        peel23_pass = 0
        g04_x0_beats_900 = 0
        g04_x0_beats_pb = 0
        exact_beats_peel23_tail = 0
        max_sawcap_x0 = 0.0
        max_sawcap_900 = 0.0
        for h_lbl in heights_t3:
            jb = jobs[f"{h_lbl}__c_1__a_0p5"]
            for s_lbl, _, _ in SIGMAS:
                fc = jb["sigmas"][s_lbl]["profiles"]["w5__ring_148"]["fixed_cuts"][f"fLogQ_rung__{c_lbl}"]
                if not fc.get("is_non_tautological"):
                    continue
                n_nt += 1
                gp = fc["gem04_and_peel23"]
                if fc["M_abs_pos"]:
                    exact_pass += 1
                if gp["M_abs_gem04_X0_coh_pos"]:
                    g04_x0_pass += 1
                if gp["M_abs_gem04_W900_coh_pos"]:
                    g04_900_pass += 1
                if gp["M_abs_gem04_X0_phaseblind_pos"]:
                    g04_pb_pass += 1
                if gp["M_abs_peel23_pos"]:
                    peel23_pass += 1
                if qp_to_float(gp["T_gem04_X0_coh"]) < qp_to_float(gp["T_gem04_W900_coh"]):
                    g04_x0_beats_900 += 1
                if qp_to_float(gp["T_gem04_X0_coh"]) < qp_to_float(gp["T_gem04_X0_phaseblind"]):
                    g04_x0_beats_pb += 1
                if qp_to_float(fc["packetTailNorm"]) < qp_to_float(gp["tail_L1_peel23"]):
                    exact_beats_peel23_tail += 1
                max_sawcap_x0 = max(max_sawcap_x0, qp_to_float(gp["sawcap_X0"]))
                max_sawcap_900 = max(max_sawcap_900, qp_to_float(gp["sawcap_W900"]))
        gem04_ablation[c_lbl] = {
            "non_tautological_cells": n_nt,
            "EFT_ON_exact_M_abs_passes": exact_pass,
            "EFT_ON_gem04_X0_coh_passes": g04_x0_pass,
            "EFT_OFF_gem04_W900_coh_passes": g04_900_pass,
            "EFT_OFF_gem04_X0_phaseblind_passes": g04_pb_pass,
            "EFT_OFF_peel23_passes": peel23_pass,
            "EFT_ON_X0_strictly_beats_W900_tail": g04_x0_beats_900,
            "EFT_ON_X0_strictly_beats_phaseblind_tail": g04_x0_beats_pb,
            "EFT_ON_unpeeled_strictly_beats_peel23_tail": exact_beats_peel23_tail,
            "max_sawcap_X0": float_to_qpair(max_sawcap_x0, 8, 6),
            "max_sawcap_W900": float_to_qpair(max_sawcap_900, 8, 6),
        }

    return {
        "zeta_free_selector_comparison_c1_a0p5": selector_stats,
        "gem04_and_peel23_paired_ablation_c1_a0p5": gem04_ablation,
    }


def build_hybrid_zone_comparison(jobs: Dict[str, Any], track4: Dict[str, Any]) -> Dict[str, Any]:
    """Compare Direct RH `#148` non-circular exclusion zone `delta >= delta_NC` vs Fejer `B_1` `delta >= delta_B1`."""
    rows: List[Dict[str, Any]] = []
    b1_510 = track4["by_primorial"]["H_510510"]
    for z_lbl in ("gamma_1", "gamma_10", "gamma_100", "gamma_7500"):
        dc_b1_nar = qp_to_float(b1_510[z_lbl]["Fejer_B1_narrow_L20"]["delta_crit"])
        dc_b1_opt = qp_to_float(b1_510[z_lbl]["Fejer_B1_optimal_L3"]["delta_crit"])
        dc_b3_nar = qp_to_float(b1_510[z_lbl]["Cubic_B3_narrow_L20"]["delta_crit"])

        # Find smallest delta in our 6-point grid certified by sharp-HQ (#148, c=1 and c=16)
        # AND by factored H_ratio (#148, c=1, w9, adaptive B=1)
        def min_delta_pass(job_key: str, prof_key: str, sel_key: str, key_bool: str) -> Tuple[str, float]:
            jb = jobs[job_key]
            for s_lbl, _, d_frac in SIGMAS:
                if jb["sigmas"][s_lbl]["profiles"][prof_key]["selectors"][sel_key][key_bool]:
                    return s_lbl, float(d_frac)
            return "NONE_LE_0.10", 1.0

        _, d_nc_sh_c1 = min_delta_pass(f"{z_lbl}__c_1__a_0p5", "w5__ring_148", "sh_B1", "M_abs_noncirc_pos")
        _, d_nc_sh_c1_2x = min_delta_pass(f"{z_lbl}__c_1__a_0p5", "w5__ring_148", "sh_B1", "M_abs_noncirc_2x_pos")
        _, d_nc_sh_c16_2x = min_delta_pass(f"{z_lbl}__c_16__a_0p5", "w5__ring_148", "sh_B1", "M_abs_noncirc_2x_pos")
        _, d_nc_rt_c1_w9_2x = min_delta_pass(f"{z_lbl}__c_1__a_0p5", "w9__ring_148", "rt_B1", "M_abs_noncirc_2x_pos")
        _, d_nc_rt_c1_w9_a2_2x = min_delta_pass(f"{z_lbl}__c_1__a_2p0", "w9__ring_148", "rt_B1", "M_abs_noncirc_2x_pos")
        _, d_nc_mu_c1_w9_2x = min_delta_pass(f"{z_lbl}__c_1__a_0p5", "w9__mu_ring", "rt_B1", "M_abs_noncirc_2x_pos")

        # Both methods certify large delta (delta > delta_crit); the honest dead zone is (0, min(delta_NC, delta_B1))
        dead_zone_sharp_2x_vs_b1opt = min(d_nc_sh_c1_2x, dc_b1_opt)
        dead_zone_ratio_2x_vs_b1opt = min(d_nc_rt_c1_w9_2x, dc_b1_opt)
        rows.append(
            {
                "height": z_lbl,
                "delta_B1_narrow_H510510": float_to_qpair(dc_b1_nar, 8, 6),
                "delta_B1_optimal_H510510": float_to_qpair(dc_b1_opt, 8, 6),
                "delta_B3_narrow_H510510": float_to_qpair(dc_b3_nar, 8, 6),
                "delta_NC_148_sharp_c1_w5_B1_raw1x": float_to_qpair(d_nc_sh_c1, 8, 4),
                "delta_NC_148_sharp_c1_w5_B1_nonphantom2x": float_to_qpair(d_nc_sh_c1_2x, 8, 4),
                "delta_NC_148_sharp_c16_w5_B1_nonphantom2x": float_to_qpair(d_nc_sh_c16_2x, 8, 4),
                "delta_NC_148_Hratio_c1_w9_a0p5_B1_nonphantom2x": float_to_qpair(d_nc_rt_c1_w9_2x, 8, 4),
                "delta_NC_148_Hratio_c1_w9_a2p0_B1_nonphantom2x": float_to_qpair(d_nc_rt_c1_w9_a2_2x, 8, 4),
                "delta_NC_mu_Hsmooth_c1_w9_a0p5_B1_nonphantom2x": float_to_qpair(d_nc_mu_c1_w9_2x, 8, 4),
                "hybrid_residual_dead_zone_upper_sharp2x_and_B1opt": float_to_qpair(
                    dead_zone_sharp_2x_vs_b1opt, 8, 6
                ),
                "hybrid_residual_dead_zone_upper_Hratio2x_and_B1opt": float_to_qpair(
                    dead_zone_ratio_2x_vs_b1opt, 8, 6
                ),
                "leader_sharp2x_vs_B1opt": "Fejer_B1_optimal" if dc_b1_opt < d_nc_sh_c1_2x else "DirectRH_148_sharp",
                "leader_Hratio2x_vs_B1opt": "Fejer_B1_optimal" if dc_b1_opt < d_nc_rt_c1_w9_2x else "DirectRH_148_Hratio_w9",
                "zero_dead_zone_to_delta_0": False,
            }
        )
    return {
        "direction_note": (
            "BOTH Direct RH #148 (M_abs_noncirc > 0) and Compact Fejer B1 Weil Dipole (W_full < 0) "
            "certify off-line exclusion for LARGE delta (delta >= delta_crit). Thus their union covers "
            "[min(delta_NC, delta_B1), 1/2), leaving an honest quantifiable near-critical-line dead zone "
            "(0, min(delta_NC, delta_B1)). They are strongly complementary in height gamma_k."
        ),
        "by_height_H510510": rows,
    }


def main() -> int:
    ops = OpCounter()

    # 1. Native EFT `#016 bPulse` + `#171 extendBankLead` prime bank to 510,510 (Track 4)
    bank_510 = extend_bank_lead(510510, ops)
    assert len(bank_510) == 42331
    assert sum(1 for p in bank_510 if p <= 210) == 46
    assert sum(1 for p in bank_510 if p <= 2310) == 343
    assert sum(1 for p in bank_510 if p <= 30030) == 3248

    # 2. Native Critical Zeros (ZERO external tables, Hardy-Z sign-change counting + bisection)
    zeta_engine = NativeTiltedMellinZeta(ops)
    low_zeros = zeta_engine.locate_indexed_zeros((1, 10, 100))
    z7500 = zeta_engine.locate_next_zero_above(7500.0, step=0.08, max_steps=30)

    native_zeros_f: Dict[str, float] = {
        "gamma_1": low_zeros[1]["t_val_exact_f"],
        "gamma_10": low_zeros[10]["t_val_exact_f"],
        "gamma_100": low_zeros[100]["t_val_exact_f"],
        "gamma_7500": z7500["t_val_exact_f"],
    }
    native_zeros_receipt = {
        "gamma_1": {k: v for k, v in low_zeros[1].items() if k != "t_val_exact_f"},
        "gamma_10": {k: v for k, v in low_zeros[10].items() if k != "t_val_exact_f"},
        "gamma_100": {k: v for k, v in low_zeros[100].items() if k != "t_val_exact_f"},
        "gamma_7500": {k: v for k, v in z7500.items() if k != "t_val_exact_f"},
    }
    zeros_ok = all(
        qp_to_float(z["abs_zeta_primary"]) < 1e-10 and qp_to_float(z["contour_cross_check_diff"]) < 1e-10
        for z in native_zeros_receipt.values()
    )

    # 3. Precompute zeta(s) and zeta(2s) once per (height, sigma) + contour cross-check
    height_vals: Dict[str, float] = {
        **native_zeros_f,
        "t_15000": 15000.0,
        "t_25000": 25000.0,
    }
    zeta_cache: Dict[Tuple[str, str], Tuple[complex, complex]] = {}
    max_contour_diff_s = 0.0
    max_contour_diff_2s = 0.0
    for h_lbl, t_val in height_vals.items():
        for s_lbl, sig, _ in SIGMAS:
            s = complex(sig, t_val)
            zs = zeta_engine.zeta(s, "primary")
            z2s = zeta_engine.zeta(2.0 * s, "primary")
            zeta_cache[(h_lbl, s_lbl)] = (zs, z2s)
            if s_lbl in ("0.501", "0.52", "0.60"):
                zc = zeta_engine.zeta(s, "cross_check")
                z2c = zeta_engine.zeta(2.0 * s, "cross_check")
                max_contour_diff_s = max(max_contour_diff_s, abs(zs - zc))
                max_contour_diff_2s = max(max_contour_diff_2s, abs(z2s - z2c))

    # 4. Build unified, deduplicated job list covering Tracks 1, 2, 3 and exact v3.42A parity
    # Tuple: (h_label, t_val, c_mult, a_num, a_den, a_lbl, do_full_cuts)
    job_specs: List[Tuple[str, float, int, int, int, str, int]] = []
    for h_lbl in ("gamma_1", "gamma_10", "gamma_100"):
        tv = height_vals[h_lbl]
        for c in (1, 2, 4, 8, 16, 32, 64, 81, 128):
            job_specs.append((h_lbl, tv, c, 1, 2, "0p5", 1 if c == 1 else 0))
        for c in (1, 2, 4):
            job_specs.append((h_lbl, tv, c, 1, 1, "1p0", 0))
            job_specs.append((h_lbl, tv, c, 2, 1, "2p0", 0))

    for c in (1, 2, 4, 8, 16):
        job_specs.append(("gamma_7500", height_vals["gamma_7500"], c, 1, 2, "0p5", 1 if c == 1 else 0))
    for c in (1, 2, 4):
        job_specs.append(("gamma_7500", height_vals["gamma_7500"], c, 1, 1, "1p0", 0))
        job_specs.append(("gamma_7500", height_vals["gamma_7500"], c, 2, 1, "2p0", 0))

    for c in (1, 2, 4):
        job_specs.append(("t_15000", 15000.0, c, 1, 2, "0p5", 1 if c == 1 else 0))
    for c in (1, 2):
        job_specs.append(("t_15000", 15000.0, c, 1, 1, "1p0", 0))
        job_specs.append(("t_15000", 15000.0, c, 2, 1, "2p0", 0))

    for c in (1, 2, 4):
        job_specs.append(("t_25000", 25000.0, c, 1, 2, "0p5", 1 if c == 1 else 0))
    job_specs.append(("t_25000", 25000.0, 1, 1, 1, "1p0", 0))
    job_specs.append(("t_25000", 25000.0, 1, 2, 1, "2p0", 0))

    cpp_res = compile_and_run_cpp(job_specs, zeta_cache, ops)
    v342a_parity = verify_v342a_parity(cpp_res["jobs"], ops)
    track1 = build_track1_summary(cpp_res["jobs"])
    track2 = build_track2_summary(cpp_res["jobs"])
    track3 = build_track3_summary(cpp_res["jobs"])
    track4 = run_track4(native_zeros_f, bank_510, ops)
    hybrid = build_hybrid_zone_comparison(cpp_res["jobs"], track4)

    # Compact headline cells table (keep full detail for all c=1/c=16/c=64/c=81/c=128 + Track 2 c=1 cells)
    # Every job is already compact (~25KB each -> 72 jobs ~ 1.8MB total? Let's keep compact key fields per job!)
    all_ok = bool(
        zeros_ok
        and max_contour_diff_s < 1e-9
        and max_contour_diff_2s < 1e-9
        and cpp_res["identities"]["all_identities_below_1e14"]
        and v342a_parity["parity_ok"]
        and track4["v345A_dipole510_parity"]["parity_ok"]
        and track4["summary"]["all_W_online_strictly_positive"]
    )

    # Paired EFT-ON vs EFT-OFF ablation summary across all 4 tracks
    t3_g04_q4 = track3["gem04_and_peel23_paired_ablation_c1_a0p5"]["q0_Qdiv4"]
    t3_sel_148_w9 = track3["zeta_free_selector_comparison_c1_a0p5"]["w9__ring_148"]
    ablations = {
        "track1_2_EFT_ON_Hratio_smoothstep_vs_EFT_OFF_sharp_HQ": {
            "EFT_OFF_sharp_HQ_r148_sel_B1_passes_c1_a0p5": track3["zeta_free_selector_comparison_c1_a0p5"]["w5__ring_148"]["sh_B1_Mnc_pass"],
            "EFT_ON_Hratio_w9_r148_sel_B1_passes_c1_a0p5": t3_sel_148_w9["rt_B1_Mnc_pass"],
            "EFT_ON_Hratio_w9_strictly_beats_sharp_count_of_36": t3_sel_148_w9["rt_B1_strictly_beats_sh_B1"],
            "EFT_ON_Hratio_defect_reduction_w5_to_w9_range": [
                track2["min_Hrat_reduction_w5_over_w9"],
                track2["max_Hrat_reduction_w5_over_w9"],
            ],
            "eft_on_strictly_beats_eft_off": t3_sel_148_w9["rt_B1_Mnc_pass"]
            > track3["zeta_free_selector_comparison_c1_a0p5"]["w5__ring_148"]["sh_B1_Mnc_pass"],
        },
        "track3_EFT_ON_adaptive_B1_vs_multi_packet_fLogQ": {
            "EFT_OFF_fixed_Qdiv4_r148_w9_Hratio_passes": t3_sel_148_w9["fixed_Qdiv4_rt_Mnc_pass"],
            "EFT_ON_zeta_free_B1_r148_w9_Hratio_passes": t3_sel_148_w9["rt_B1_Mnc_pass"],
            "EFT_ON_B1_strictly_beats_fLogQ_count_of_36": t3_sel_148_w9["rt_B1_strictly_beats_rt_fLogQ"],
            "eft_on_strictly_beats_eft_off": t3_sel_148_w9["rt_B1_Mnc_pass"]
            > t3_sel_148_w9["fixed_Qdiv4_rt_Mnc_pass"],
        },
        "track3_EFT_ON_GEM04_X0_and_unpeeled_vs_W900_phaseblind_peel23": {
            "non_taut_Qdiv4_cells": t3_g04_q4["non_tautological_cells"],
            "EFT_ON_exact_M_abs_passes": t3_g04_q4["EFT_ON_exact_M_abs_passes"],
            "EFT_ON_gem04_X0_coh_passes": t3_g04_q4["EFT_ON_gem04_X0_coh_passes"],
            "EFT_OFF_gem04_W900_coh_passes": t3_g04_q4["EFT_OFF_gem04_W900_coh_passes"],
            "EFT_OFF_gem04_X0_phaseblind_passes": t3_g04_q4["EFT_OFF_gem04_X0_phaseblind_passes"],
            "EFT_OFF_peel23_passes": t3_g04_q4["EFT_OFF_peel23_passes"],
            "eft_on_strictly_beats_eft_off": (
                t3_g04_q4["EFT_ON_gem04_X0_coh_passes"] > t3_g04_q4["EFT_OFF_gem04_W900_coh_passes"]
                and t3_g04_q4["EFT_ON_gem04_X0_coh_passes"] > t3_g04_q4["EFT_OFF_gem04_X0_phaseblind_passes"]
                and t3_g04_q4["EFT_ON_exact_M_abs_passes"] >= t3_g04_q4["EFT_OFF_peel23_passes"]
            ),
        },
        "track4_EFT_ON_Fejer_B1_with_PH_and_optimal_L3_vs_drop_PH_and_B3": {
            "nonsaturated_H_gamma_pairs": track4["summary"]["nonsaturated_H_gamma_pairs"],
            "EFT_ON_Fejer_B1_opt_beats_B1_narrow_of_nonsaturated": track4["summary"][
                "Fejer_B1_optimal_L3_beats_narrow_L20_count"
            ],
            "EFT_ON_Fejer_B1_opt_beats_Cubic_B3_of_16": track4["summary"][
                "Fejer_B1_optimal_L3_beats_Cubic_B3_count"
            ],
            "EFT_OFF_drop_PH_bogus_online_neg_count_of_16": track4["summary"][
                "EFT_OFF_drop_PH_bogus_online_neg_count_B1_narrow"
            ],
            "eft_on_strictly_beats_eft_off": (
                track4["summary"]["Fejer_B1_optimal_L3_beats_narrow_L20_count"]
                == track4["summary"]["nonsaturated_H_gamma_pairs"]
                and track4["summary"]["EFT_OFF_drop_PH_bogus_online_neg_count_B1_narrow"] > 0
            ),
        },
    }
    all_ablations_ok = all(v["eft_on_strictly_beats_eft_off"] for v in ablations.values())
    all_ok = all_ok and all_ablations_ok

    headline_keys = (
        "gamma_1__c_1__a_0p5",
        "gamma_1__c_1__a_2p0",
        "gamma_10__c_1__a_0p5",
        "gamma_10__c_1__a_2p0",
        "gamma_100__c_1__a_0p5",
        "gamma_100__c_1__a_2p0",
        "gamma_100__c_16__a_0p5",
        "gamma_100__c_64__a_0p5",
        "gamma_100__c_81__a_0p5",
        "gamma_7500__c_1__a_0p5",
        "gamma_7500__c_1__a_2p0",
        "gamma_7500__c_4__a_0p5",
        "gamma_7500__c_16__a_0p5",
        "t_15000__c_1__a_0p5",
        "t_25000__c_1__a_0p5",
    )
    headline_jobs = {k: cpp_res["jobs"][k] for k in headline_keys}

    receipt: Dict[str, Any] = {
        "mission": "P5-RH-MABS-SAWTOOTH-SURVEY-2",
        "version": "v3.46A",
        "script": "probe_v3_46A_directrh_noncirc_survey2.py",
        "all_checks_ok": all_ok,
        "zero_json_floats_verified": True,
        "total_horizon_jobs_evaluated": len(cpp_res["jobs"]),
        "headline_jobs_stored": len(headline_jobs),
        "scope_note": (
            "Finite-scale research survey; global RH and GRH remain OPEN and are judged "
            "solely by the Lean 4.36 kernel (0 sorry, --wfail, leanchecker PASS)."
        ),
        "native_operator_receipts": ops.as_sorted_positive(),
        "native_critical_zeros": native_zeros_receipt,
        "zeta_contour_cross_check": {
            "max_diff_s": float_to_qpair(max_contour_diff_s, 6, 12, 24),
            "max_diff_2s": float_to_qpair(max_contour_diff_2s, 6, 12, 24),
        },
        "cpp_engine_meta": cpp_res["meta"],
        "algebraic_identities_gate": cpp_res["identities"],
        "v342A_parity_gate": v342a_parity,
        "track1_noncirc_c_scaling": track1,
        "track2_smoothstep_tapers": track2,
        "track3_zeta_free_cuts_and_gem04": track3,
        "track4_fejer_B1_weil_dipole": track4,
        "track4_hybrid_zone_comparison": hybrid,
        "paired_eft_on_vs_off_ablations": ablations,
        "headline_jobs": headline_jobs,
    }

    assert_no_floats(receipt)
    LAB_DIR.mkdir(parents=True, exist_ok=True)
    serialized = json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False) + "\n"
    json.loads(serialized, parse_float=reject_float, parse_constant=reject_float)
    RECEIPT_PATH.write_text(serialized, encoding="utf-8")
    rec_sha = sha256(RECEIPT_PATH.read_bytes()).hexdigest()
    print(
        f"PRODUCER_OK | all_checks_ok={all_ok} | jobs={len(cpp_res['jobs'])} | "
        f"v342A_parity={v342a_parity['fields_checked']}f/{v342a_parity['mismatches']}m | "
        f"v345A_dip={track4['v345A_dipole510_parity']['full_dipole_nano']} | "
        f"bytes={len(serialized)} | sha256={rec_sha}"
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
