#!/usr/bin/env python3
"""
Tachikoma Mission P5-GRH-BOXES-WEIL-SURVEY-2 (v3.45A — Overdue GRH/ERH Survey 2)
Primary Producer: `probe_v3_45A_grh_boxes_weil_survey2.py`

Implements Track A (95-Box `c_r3` Asymmetric Compression + `d = 9, 10` Zero-Gap Front +
Uniform All-Degree `R + 2S < 1/sqrt(d)` Analytic Moment Enclosure for `jensen_of_weyl`)
and Track B (`H = 510,510` Parity + `19# = 9,699,690` `V_pole` `L D L^T` & Dipole Ladder +
Cracking the `48x` Prime-Tail Wall via Compact-Support `[-ln H, ln H]` Fejer `B_1` / Cubic `B_3`
/ Quintic `B_5` vs Fixed-Sigma Super-Exponential Gaussian Tapers), with paired `EFT-ON` vs
`EFT-OFF` ablations and STRICT zero-float JSON receipt output (`[num, den]` rational pairs).

Strict NFF-LAW-2c & 0xFF-01 Hygiene:
  - Pure Python stdlib (`collections`, `decimal`, `fractions`, `functools`, `hashlib`,
    `json`, `math` without disallowed divisor calls, `pathlib`, `re`, `sys`).
  - Prime bank strictly via `#016 bPulse` frozen head + `#171 extendBankLead` quotient-shear
    wave extension up to `19# = 9,699,690` (`646,029` primes).
  - ZERO JSON floats (`assert_no_floats` enforced; exact `[num, den]` pairs and ints only).
  - Deterministic byte-identical replay (`sort_keys=True`, zero wall-clock timestamps).
"""
from __future__ import annotations

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import ceil, comb, factorial, floor, isqrt
from pathlib import Path
import json
import math
import re
import sys

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent
EFT_ROOT = LAB_DIR.parents[1]
RH_RESEARCH = EFT_ROOT / "RiemannHypothesis" / "Research"
RECEIPT_PATH = LAB_DIR / "receipt_v3_45A.json"

LEAN_SOURCES = [
    RH_RESEARCH / "GRH19bStieltjesJacobi" / "StieltjesJacobiHyperbolicity.lean",
    RH_RESEARCH / "GRH19bStieltjesJacobi" / "StieltjesWeylTransfer.lean",
    RH_RESEARCH / "GRH19bStieltjesJacobi" / "GRH19bTschirnhausD6To8ZeroGap.lean",
    RH_RESEARCH / "GRH19bStieltjesJacobi" / "DirectRHVPole510510AndDipoleLadder.lean",
    RH_RESEARCH / "GRH19bUnconditionalTailD5To10DischargeBridge.lean",
    RH_RESEARCH / "GRH19bFlagshipExplicitCubicTailD5To10Theorem.lean",
]

OPS: Counter = Counter()


# ============================================================================
# SECTION 0: ZERO-FLOAT RATIONAL SERIALIZATION (`[num, den]`) & CONSTANTS
# ============================================================================


def qpair(x: Fraction) -> list[int]:
    return [x.numerator, x.denominator]


def dec_to_qpair(x: Decimal, sig_digits: int = 12, min_places: int = 12) -> list[int]:
    """Convert Decimal to an exact reduced `[num, den]` rational pair with zero float usage."""
    if x == 0:
        return [0, 1]
    ax = abs(x)
    exp10 = ax.adjusted()
    places = max(min_places, sig_digits - 1 - exp10)
    if places > 36:
        places = 36
    scale = 10 ** places
    with localcontext() as ctx:
        ctx.prec = max(64, abs(exp10) + places + 20)
        scaled = int((x * Decimal(scale)).to_integral_value(rounding="ROUND_HALF_EVEN"))
    f = Fraction(scaled, scale)
    return [f.numerator, f.denominator]


def assert_no_floats(obj, path: str = "$") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden float found at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            assert_no_floats(v, f"{path}[{idx}]")


def digest_obj(obj) -> str:
    return sha256(json.dumps(obj, separators=(",", ":"), sort_keys=True).encode("utf-8")).hexdigest()


def compute_pi_dec(prec: int = 110) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 24

        def atan_inv(m: int) -> Decimal:
            m2 = Decimal(m * m)
            term = Decimal(1) / Decimal(m)
            acc = term
            k = 1
            while True:
                term = -term / m2
                add = term / Decimal(2 * k + 1)
                if add == 0:
                    break
                acc += add
                k += 1
            return acc

        res = Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))
    with localcontext() as ctx:
        ctx.prec = prec
        return +res


PI_DEC110 = compute_pi_dec(110)


def chi4_int(m: int) -> int:
    r = m & 3
    return 1 if r == 1 else (-1 if r == 3 else 0)


def chi12_int(m: int) -> int:
    r = m % 12
    return 1 if (r == 1 or r == 11) else (-1 if (r == 5 or r == 7) else 0)


def char_turn(pw: int) -> tuple[int, int, int]:
    return (
        1,
        (0, 1, 0, -1)[pw % 4],
        (0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1)[pw % 12],
    )


# ============================================================================
# SECTION 1: NATIVE #016 bPulse + #171 extendBankLead PRIME BANK TO 19#
# ============================================================================


def bpulse(q: int, base: int, slot: int) -> int:
    """#016 bPulse exact integer-division pulse."""
    x = base + slot
    return x // q - (x - 1) // q


@lru_cache(None)
def extend_bank_lead(top: int) -> tuple[int, ...]:
    """#171 extendBankLead: frozen head via direct #016 bPulse up to M = isqrt(top) + 1,
    followed by exact quotient-shear wave firing on (M, top] (M < top <= M^2).
    """
    m_head = isqrt(top) + 1
    m = 2
    head = [2]
    while m < m_head:
        t = min(m * m, m_head)
        lead = tuple(q for q in head if q * q <= t)
        for x in range(m + 1, t + 1):
            unhit = True
            for q in lead:
                if q * q > x:
                    break
                if bpulse(q, m, x - m):
                    unhit = False
                    break
            if unhit:
                head.append(x)
        m = t
    if top <= m_head:
        out = tuple(p for p in head if p <= top)
        OPS["extendBankLead_primes"] += len(out)
        return out
    # Single #171 wave extension (m_head, top] <= m_head^2 via quotient-shear multiples of frozen head
    wave_hit = bytearray(top + 1)
    for q in head:
        start = q * q
        if start <= m_head:
            start = ((m_head // q) + 1) * q
        for x in range(start, top + 1, q):
            wave_hit[x] = 1
    bank = head + [x for x in range(m_head + 1, top + 1) if not wave_hit[x]]
    OPS["extendBankLead_primes"] += len(bank)
    return tuple(bank)


# ============================================================================
# SECTION 2: HIGH-PRECISION POLYA-JENSEN MOMENTS & POLYNOMIAL ENGINES
# ============================================================================


def phi_kernel_scaled_dec(kern: str, u: Decimal, x_ref: Decimal, pi_d: Decimal, cutoff: int = 225) -> Decimal:
    """Exact Polya kernel Phi_K(u) * exp(x_ref) matching Lean flagshipGamma K verbatim."""
    e2u = (Decimal(2) * u).exp()
    dcut = Decimal(cutoff)
    if kern == "xi":
        eh = (u * Decimal("0.5")).exp()
        x1 = pi_d * e2u
        acc = (Decimal(4) * x1 * x1 - Decimal(6) * x1) * (x_ref - x1).exp()
        m = 2
        while True:
            xm = x1 * Decimal(m * m)
            if xm - x1 > dcut:
                break
            acc += (Decimal(4) * xm * xm - Decimal(6) * xm) * (x_ref - xm).exp()
            m += 1
        return Decimal(2) * eh * acc
    if kern == "chi4":
        e32 = (u * Decimal("1.5")).exp()
        x1 = (pi_d / Decimal(4)) * e2u
        acc = (x_ref - x1).exp()
        m = 3
        while True:
            c = chi4_int(m)
            if c != 0:
                xm = x1 * Decimal(m * m)
                if xm - x1 > dcut:
                    break
                acc += Decimal(c * m) * (x_ref - xm).exp()
            m += 2
        return Decimal(4) * e32 * acc
    if kern == "chi12":
        eh = (u * Decimal("0.5")).exp()
        x1 = (pi_d / Decimal(12)) * e2u
        acc = (x_ref - x1).exp()
        m = 5
        while True:
            c = chi12_int(m)
            if c != 0:
                xm = x1 * Decimal(m * m)
                if xm - x1 > dcut:
                    break
                acc += Decimal(c) * (x_ref - xm).exp()
            m += 2
        return Decimal(4) * eh * acc
    raise ValueError(f"Unknown kernel: {kern}")


def find_saddle_mode_dec(kern: str, n_eff_num: int, n_eff_den: int = 2) -> tuple[Decimal, Decimal]:
    """Pure-Decimal Newton saddle-point finder (zero float usage for 100% reproducibility)."""
    with localcontext() as ctx:
        ctx.prec = 30
        pi_d = +PI_DEC110
        c0 = pi_d if kern == "xi" else (pi_d / Decimal(4) if kern == "chi4" else pi_d / Decimal(12))
        alpha = Decimal("4.5") if kern == "xi" else (Decimal("1.5") if kern == "chi4" else Decimal("0.5"))
        n_eff = Decimal(n_eff_num) / Decimal(n_eff_den)
        ratio = n_eff / c0
        u = max(Decimal("0.3"), Decimal("0.5") * max(Decimal(2), ratio).ln())
        for _ in range(36):
            x = c0 * (Decimal(2) * u).exp()
            if kern == "xi":
                f = (
                    Decimal(2) * n_eff / u
                    + Decimal("0.5")
                    + Decimal(2) * x * (Decimal(8) * x - Decimal(6)) / (Decimal(4) * x * x - Decimal(6) * x)
                    - Decimal(2) * x
                )
            else:
                f = Decimal(2) * n_eff / u + alpha - Decimal(2) * x
            df = -Decimal(2) * n_eff / (u * u) - Decimal(4) * x
            step = f / df
            u = max(Decimal("0.05"), u - step)
            if abs(step) < Decimal("1e-20"):
                break
        sig = Decimal(1) / max(
            Decimal("1e-6"), Decimal(2) * n_eff / (u * u) + Decimal(4) * c0 * (Decimal(2) * u).exp()
        ).sqrt()
        # Quantize to 12 decimal places for exact deterministic integration window
        q12 = Decimal("1e-12")
        return u.quantize(q12), sig.quantize(q12)


@lru_cache(maxsize=4096)
def gamma_block_dec(
    kern: str, n: int, d: int, n_pts: int = 180, prec: int = 90
) -> tuple[tuple[Decimal, ...], tuple[Decimal, ...]]:
    """Compute `(ratios, log_M)` for `k = 0..d` at `prec = 90` digits via composite trapezoid rule."""
    OPS["flagshipGamma_blocks_90d"] += 1
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = +PI_DEC110
        c0 = pi_d if kern == "xi" else (pi_d / Decimal(4) if kern == "chi4" else pi_d / Decimal(12))
        if n == 0:
            da, db = Decimal(0), Decimal("4.4")
            um = Decimal(1)
            x_ref = c0
            ne = max(n_pts, 280)
        else:
            um, sig = find_saddle_mode_dec(kern, 2 * n + d, 2)
            da = max(Decimal(0), um - Decimal("18.5") * sig)
            db = um + Decimal("18.5") * sig
            x_ref = c0 * (Decimal(2) * um).exp()
            ne = n_pts
        h = (db - da) / Decimal(ne)
        sums = [Decimal(0)] * (d + 1)
        for i in range(ne + 1):
            u = da + h * Decimal(i)
            if u == 0 and n > 0:
                continue
            wt = Decimal("0.5") if (i == 0 or i == ne) else Decimal(1)
            val = wt * phi_kernel_scaled_dec(kern, u, x_ref, pi_d)
            if n > 0:
                val *= ((u / um) ** 2) ** n
            u2 = u * u
            for k in range(d + 1):
                sums[k] += val
                val *= u2
        ratios = [Decimal(1)]
        fr = Decimal(1)
        I0 = sums[0]
        for k in range(1, d + 1):
            fr /= Decimal(2 * (2 * (n + k - 1) + 1))
            ratios.append((sums[k] / I0) * fr)
        log_um = um.ln() if n > 0 else Decimal(0)
        log_m = [(h * sums[k]).ln() + Decimal(2 * n) * log_um - x_ref for k in range(d + 1)]
        return tuple(ratios), tuple(log_m)


def compute_prefix_moments_dec(
    kern: str, max_n: int, n_pts: int = 1200, u_max_str: str = "5.8", prec: int = 80
) -> list[Decimal]:
    """Single-pass high-precision Polya moments `gamma_K(0..max_n)` matching Lean flagshipGamma K."""
    OPS["flagshipGamma_prefix_sweeps"] += 1
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = +PI_DEC110
        db = Decimal(u_max_str)
        h = db / Decimal(n_pts)
        sums = [Decimal(0)] * (max_n + 1)
        for i in range(n_pts + 1):
            u = h * Decimal(i)
            wt = Decimal("0.5") if (i == 0 or i == n_pts) else Decimal(1)
            e2u = (Decimal(2) * u).exp()
            if kern == "xi":
                eh = (u * Decimal("0.5")).exp()
                x1 = pi_d * e2u
                if x1 > Decimal(5600):
                    continue
                v = Decimal(2) * eh * (Decimal(4) * x1 * x1 - Decimal(6) * x1) * (-x1).exp()
                m = 2
                while True:
                    xm = x1 * Decimal(m * m)
                    if xm - x1 > Decimal(210):
                        break
                    v += Decimal(2) * eh * (Decimal(4) * xm * xm - Decimal(6) * xm) * (-xm).exp()
                    m += 1
            elif kern == "chi4":
                e32 = (u * Decimal("1.5")).exp()
                x1 = (pi_d / Decimal(4)) * e2u
                if x1 > Decimal(5600):
                    continue
                v = Decimal(4) * e32 * (-x1).exp()
                m = 3
                while True:
                    c = chi4_int(m)
                    if c != 0:
                        xm = x1 * Decimal(m * m)
                        if xm - x1 > Decimal(210):
                            break
                        v += Decimal(4 * c * m) * e32 * (-xm).exp()
                    m += 2
            else:
                eh = (u * Decimal("0.5")).exp()
                x1 = (pi_d / Decimal(12)) * e2u
                if x1 > Decimal(5600):
                    continue
                v = Decimal(4) * eh * (-x1).exp()
                m = 5
                while True:
                    c = chi12_int(m)
                    if c != 0:
                        xm = x1 * Decimal(m * m)
                        if xm - x1 > Decimal(210):
                            break
                        v += Decimal(4 * c) * eh * (-xm).exp()
                    m += 2
            u2 = u * u
            pf = wt * h * v
            for n in range(max_n + 1):
                sums[n] += pf
                if u == 0:
                    break
                pf *= u2
        gam: list[Decimal] = []
        fac = Decimal(1)
        for n in range(max_n + 1):
            if n > 0:
                fac /= Decimal(2 * (2 * n - 1))
            gam.append(sums[n] * fac)
        return gam


@lru_cache(None)
def hermite_coeffs_int(d: int) -> tuple[int, ...]:
    h0 = [1]
    if d == 0:
        return (1,)
    h1 = [0, 1]
    if d == 1:
        return (0, 1)
    for n in range(2, d + 1):
        hn = [0] * (n + 1)
        for i, c in enumerate(h1):
            hn[i + 1] += c
        for i, c in enumerate(h0):
            hn[i] -= (n - 1) * c
        h0, h1 = h1, hn
    return tuple(h1)


def poly_eval_dec(c: list[Decimal] | tuple[Decimal, ...], x: Decimal) -> Decimal:
    acc = Decimal(0)
    for v in reversed(c):
        acc = acc * x + v
    return acc


def poly_roots_dec(c: list[Decimal] | tuple[Decimal, ...], prec: int = 56) -> list[Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec
        d = len(c) - 1
        lead = c[-1]
        mc = [v / lead for v in c]
        if d == 1:
            return [-mc[0]]
        dc = [Decimal(i) * mc[i] for i in range(1, d + 1)]
        crit = poly_roots_dec(dc, prec)
        R = Decimal(1) + max(abs(v) for v in mc[:-1])
        pts = [-R] + crit + [R]
        roots: list[Decimal] = []
        tol = Decimal(10) ** (-(prec - 10))
        for a, b in zip(pts, pts[1:]):
            fa = poly_eval_dec(mc, a)
            fb = poly_eval_dec(mc, b)
            if fa == 0:
                roots.append(a)
                continue
            if fb == 0:
                continue
            assert (fa > 0) != (fb > 0), f"Non-real root bracket d={d}"
            lo, hi = a, b
            for _ in range(230):
                mid = (lo + hi) / Decimal(2)
                fm = poly_eval_dec(mc, mid)
                if fm == 0 or hi - lo < tol:
                    lo = hi = mid
                    break
                if (fm > 0) == (fa > 0):
                    lo = mid
                else:
                    hi = mid
            roots.append((lo + hi) / Decimal(2))
        assert len(roots) == d
        return roots


@lru_cache(None)
def hermite_roots_dec(d: int, prec: int = 56) -> tuple[Decimal, ...]:
    OPS["hermiteProbPoly_roots"] += 1
    return tuple(poly_roots_dec([Decimal(v) for v in hermite_coeffs_int(d)], prec))


def fact_read_coeffs_dec(mode: bool, d: int, n: int, prec: int = 85) -> list[Decimal]:
    """Monic `factRead mode d n` coefficients matching Lean `GRH19bAllDegreeRolleSturm.lean`."""
    OPS["factRead_evals"] += 1
    with localcontext() as ctx:
        ctx.prec = prec
        a = Decimal(n) + Decimal("0.5")
        b = Decimal(d - 1) if mode else Decimal(0)
        t = (a.sqrt() + (a + Decimal(d - 1)).sqrt()) / Decimal(2) if mode else a / (a + Decimal(1)).sqrt()
        p0 = [Decimal(1)]
        p1 = [-b / t, Decimal(1)]
        if d == 1:
            return p1
        for k in range(d - 1):
            c_shift = (Decimal(2 * (k + 1)) - b) / t
            c_edge = Decimal(k + 1) * (a + Decimal(k)) / (t * t)
            pn = [Decimal(0)] * (k + 3)
            for i, v in enumerate(p1):
                pn[i + 1] += v
                pn[i] += c_shift * v
            for i, v in enumerate(p0):
                pn[i] -= c_edge * v
            p0, p1 = p1, pn
        return p1


def tschirnhaus_normalize_monic_dec(mc: list[Decimal], d: int, prec: int = 85) -> list[Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec
        mu = mc[d - 1] / Decimal(d)
        c_sh = [Decimal(0)] * (d + 1)
        for j in range(d + 1):
            cj = mc[j]
            mp = Decimal(1)
            for r in range(j + 1):
                c_sh[j - r] += cj * Decimal(comb(j, r)) * mp
                mp *= -mu
        assert c_sh[d - 2] < 0
        lam = (-c_sh[d - 2] / Decimal(comb(d, 2))).sqrt()
        return [c_sh[m] * (lam ** (m - d)) for m in range(d + 1)]


def normalize_jensen_from_ratios_dec(ratios: tuple[Decimal, ...] | list[Decimal], d: int, prec: int = 85):
    OPS["tschirnhausNormalize_calls"] += 1
    with localcontext() as ctx:
        ctx.prec = prec
        A = ratios[1]
        delta2 = Decimal(1) - ratios[2] / (A * A)
        assert delta2 > 0
        delta = delta2.sqrt()
        nr = [ratios[k] / (A ** k) for k in range(d + 1)]
        c_un: list[Decimal] = []
        for j in range(d + 1):
            s = Decimal(0)
            for k in range(j, d + 1):
                term = Decimal(comb(d, k) * comb(k, j)) * nr[k]
                s = s - term if ((k - j) & 1) else s + term
            c_un.append(s * (delta ** (j - d)))
        cd = c_un[d]
        c_un_monic = [v / cd for v in c_un]
        c_tsch = tschirnhaus_normalize_monic_dec(c_un_monic, d, prec)
        return c_un, c_un_monic, c_tsch, delta


def tschirnhaus_direct_from_gam(gam: list[Decimal], d: int, n: int, prec: int = 75) -> list[Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec
        g_d = gam[n + d]
        mc = [Decimal(comb(d, j)) * gam[n + j] / g_d for j in range(d + 1)]
        return tschirnhaus_normalize_monic_dec(mc, d, prec)


def stieltjes_derivative_jacobi(mc: list[Decimal], prec: int = 80) -> tuple[list[Decimal], list[Decimal], bool]:
    """Exact Stieltjes-derivative Euclidean decomposition `(P, P'/d) -> (diag, off^2)` matching Lean."""
    OPS["stieltjes_jacobi_decomps"] += 1
    with localcontext() as ctx:
        ctx.prec = prec
        d = len(mc) - 1
        p_cur = list(mc)
        p_prv = [Decimal(i) * mc[i] / Decimal(d) for i in range(1, d + 1)]
        diag: list[Decimal] = []
        off2: list[Decimal] = []
        for k in range(d, 0, -1):
            a = p_prv[k - 2] - p_cur[k - 1] if k >= 2 else -p_cur[0]
            diag.append(a)
            if k == 1:
                break
            rem = [Decimal(0)] * (k - 1)
            for j in range(k - 1):
                v = p_cur[j]
                if j >= 1:
                    v -= p_prv[j - 1]
                v += a * p_prv[j]
                rem[j] = v
            b2 = -rem[k - 2]
            off2.append(b2)
            if b2 <= 0:
                diag.reverse()
                off2.reverse()
                return diag, off2, False
            p_next = [v / (-b2) for v in rem]
            p_cur, p_prv = p_prv, p_next
        diag.reverse()
        off2.reverse()
        return diag, off2, True


def check_poly_box_ivt(d: int, coeffs: list[tuple[int, int]], p_nodes: list[int], Q: int) -> bool:
    """Exact mirror of Lean `checkPolyBoxIVT`."""
    OPS["checkPolyBoxIVT_calls"] += 1
    if d < 1 or Q <= 0 or len(coeffs) != d + 1 or len(p_nodes) != d + 1:
        return False
    if not (coeffs[d][0] > 0 or coeffs[d][1] < 0):
        return False
    for a, b in zip(p_nodes, p_nodes[1:]):
        if not (a < b):
            return False
    for j, p in enumerate(p_nodes):
        lo = 0
        hi = 0
        for m in range(d + 1):
            w = (p ** m) * (Q ** (d - m))
            if w >= 0:
                lo += coeffs[m][0] * w
                hi += coeffs[m][1] * w
            else:
                lo += coeffs[m][1] * w
                hi += coeffs[m][0] * w
        if (d - j) % 2 == 0:
            if not (lo > 0):
                return False
        else:
            if not (hi < 0):
                return False
    return True


# ============================================================================
# SECTION 3: PURE-INTEGER `IV_SCALE = 10^44` ENGINE FOR TRACK A.1
# ============================================================================

IV_DIGS = 44
IV_SCALE = 10 ** IV_DIGS
IV = tuple[int, int]


def _fl(a: int, b: int) -> int:
    return a // b


def _cl(a: int, b: int) -> int:
    return -((-a) // b)


def iv_rat(num: int, den: int = 1) -> IV:
    if den < 0:
        num, den = -num, -den
    return (_fl(num * IV_SCALE, den), _cl(num * IV_SCALE, den))


def iv_int(n: int) -> IV:
    v = n * IV_SCALE
    return (v, v)


def iv_add(a: IV, b: IV) -> IV:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: IV, b: IV) -> IV:
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a: IV) -> IV:
    return (-a[1], -a[0])


def iv_si(c: int, a: IV) -> IV:
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def iv_sr(num: int, den: int, a: IV) -> IV:
    if den < 0:
        num, den = -num, -den
    if num >= 0:
        return (_fl(num * a[0], den), _cl(num * a[1], den))
    return (_fl(num * a[1], den), _cl(num * a[0], den))


def iv_mul(a: IV, b: IV) -> IV:
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (_fl(min(p), IV_SCALE), _cl(max(p), IV_SCALE))


def iv_div(a: IV, b: IV) -> IV:
    assert b[0] > 0
    return (
        min(_fl(a[0] * IV_SCALE, b[1]), _fl(a[0] * IV_SCALE, b[0])),
        max(_cl(a[1] * IV_SCALE, b[1]), _cl(a[1] * IV_SCALE, b[0])),
    )


def iv_inv(b: IV) -> IV:
    assert b[0] > 0
    s2 = IV_SCALE * IV_SCALE
    return (_fl(s2, b[1]), _cl(s2, b[0]))


def iv_sqrt(a: IV) -> IV:
    assert a[0] >= 0
    lo = isqrt(a[0] * IV_SCALE)
    if a[1] == 0:
        hi = 0
    else:
        s = isqrt(a[1] * IV_SCALE)
        hi = s if (s * s == a[1] * IV_SCALE) else (s + 1)
    return (lo, hi)


def iv_pow(a: IV, e: int) -> IV:
    if e == 0:
        return (IV_SCALE, IV_SCALE)
    if e == 1:
        return a
    res = (IV_SCALE, IV_SCALE)
    base = a
    k = e
    while k > 0:
        if k & 1:
            res = iv_mul(res, base)
        k >>= 1
        if k:
            base = iv_mul(base, base)
    return res


def iv_abs_max(a: IV) -> int:
    return max(abs(a[0]), abs(a[1]))


def _iv_atan_inv_dual(m: int) -> IV:
    extra = 10 ** 12
    sc = IV_SCALE * extra
    m2 = m * m
    t_lo = _fl(sc, m)
    t_hi = _cl(sc, m)
    acc_lo = 0
    acc_hi = 0
    best_lo = 0
    best_hi = sc
    k = 1
    j = 0
    while t_hi > 0:
        if (j & 1) == 0:
            acc_lo += _fl(t_lo, k)
            acc_hi += _cl(t_hi, k)
            best_hi = acc_hi
        else:
            acc_lo -= _cl(t_hi, k)
            acc_hi -= _fl(t_lo, k)
            best_lo = acc_lo
        t_lo = _fl(t_lo, m2)
        t_hi = _cl(t_hi, m2)
        if t_hi <= 1 and j > 70:
            best_lo = min(best_lo, acc_lo - 1)
            best_hi = max(best_hi, acc_hi + 1)
            break
        k += 2
        j += 1
    return (_fl(best_lo, extra), _cl(best_hi, extra))


IV_PI: IV = iv_sub(iv_si(16, _iv_atan_inv_dual(5)), iv_si(4, _iv_atan_inv_dual(239)))
IV_SQRT_2_OVER_PI: IV = iv_sqrt(iv_div(iv_int(2), IV_PI))
IV_INV_SQRT_2PI: IV = iv_inv(iv_sqrt(iv_si(2, IV_PI)))


def _iv_exp_pt(x_sc: int) -> IV:
    if x_sc == 0:
        return (IV_SCALE, IV_SCALE)
    if x_sc < 0:
        return iv_inv(_iv_exp_pt(-x_sc))
    k = 0
    y_lo = x_sc
    y_hi = x_sc
    while y_hi > (IV_SCALE >> 2):
        y_lo = y_lo >> 1
        y_hi = (y_hi + 1) >> 1
        k += 1
    y_iv: IV = (y_lo, y_hi)
    acc: IV = (IV_SCALE, IV_SCALE)
    term: IV = (IV_SCALE, IV_SCALE)
    for n in range(1, 49):
        term = iv_sr(1, n, iv_mul(term, y_iv))
        acc = iv_add(acc, term)
    acc = (acc[0], acc[1] + max(2, term[1] + 2))
    for _ in range(k):
        acc = iv_mul(acc, acc)
    return acc


def iv_exp(a: IV) -> IV:
    return (_iv_exp_pt(a[0])[0], _iv_exp_pt(a[1])[1])


def iv_peval_pows(coeffs_iv: list[IV], x_pows: list[IV]) -> IV:
    a0 = 0
    a1 = 0
    for (c0, c1), (x0, x1) in zip(coeffs_iv, x_pows):
        if c0 == 0 and c1 == 0:
            continue
        if c0 >= 0:
            a0 += (c0 * x0) // IV_SCALE
            a1 += -((-c1 * x1) // IV_SCALE)
        elif c1 <= 0:
            a0 += (c0 * x1) // IV_SCALE
            a1 += -((-c1 * x0) // IV_SCALE)
        else:
            ps = (c0 * x0, c0 * x1, c1 * x0, c1 * x1)
            a0 += min(ps) // IV_SCALE
            a1 += -((-max(ps)) // IV_SCALE)
    return (a0, a1)


def iv_peval_nn(coeffs_iv: list[IV], x_iv: IV) -> IV:
    acc: IV = (0, 0)
    xp: IV = (IV_SCALE, IV_SCALE)
    for c in coeffs_iv:
        if c != (0, 0):
            acc = iv_add(acc, iv_mul(c, xp))
        xp = iv_mul(xp, x_iv)
    return acc


def _pow_list_iv(base: IV, max_e: int) -> list[IV]:
    out: list[IV] = [(IV_SCALE, IV_SCALE)]
    for _ in range(max_e):
        out.append(iv_mul(out[-1], base))
    return out


def _zpoly_trim(a: list[int]) -> list[int]:
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def _zpoly_add(a: list[int], b: list[int], sgn: int = 1) -> list[int]:
    n = max(len(a), len(b))
    r = [0] * n
    for i, v in enumerate(a):
        r[i] += v
    for i, v in enumerate(b):
        r[i] += sgn * v
    return _zpoly_trim(r)


def _zpoly_mul(a: list[int], b: list[int]) -> list[int]:
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return _zpoly_trim(r)


def _zpoly_pow(a: list[int], e: int) -> list[int]:
    r = [1]
    base = list(a)
    k = e
    while k > 0:
        if k & 1:
            r = _zpoly_mul(r, base)
        k >>= 1
        if k:
            base = _zpoly_mul(base, base)
    return r


def _build_std_abs_moments_iv(max_m: int = 30) -> list[IV]:
    tbl: list[IV] = []
    for m in range(max_m + 1):
        if (m & 1) == 0:
            df = 1
            for q in range(1, m, 2):
                df *= q
            tbl.append(iv_int(df))
        else:
            r = (m - 1) // 2
            tbl.append(iv_si((1 << r) * factorial(r), IV_SQRT_2_OVER_PI))
    return tbl


def _build_S2F(max_n: int = 9) -> dict[int, dict[int, int]]:
    S2 = [[0] * (max_n + 1) for _ in range(max_n + 1)]
    S2[0][0] = 1
    for n in range(1, max_n + 1):
        for k in range(1, n + 1):
            S2[n][k] = k * S2[n - 1][k] + S2[n - 1][k - 1]
    return {n: {k: S2[n][k] * factorial(k) for k in range(n + 1) if S2[n][k] > 0} for n in range(max_n + 1)}


STD_ABS_MOM_IV = _build_std_abs_moments_iv(30)
S2F_9 = _build_S2F(9)
FACT_TBL = [factorial(i) for i in range(30)]
COMB_TBL = [[comb(n, k) for k in range(n + 1)] for n in range(16)]

RAT_TEST_DEN = 1000000
RAT_TEST_NUMS: dict[int, list[int]] = {
    5: [-2334414, -741964, 741964, 2334414],
    6: [-2856970, -1355626, 0, 1355626, 2856970],
    7: [-3324257, -1889176, -616707, 616707, 1889176, 3324257],
    8: [-3750440, -2366759, -1154405, 0, 1154405, 2366759, 3750440],
    9: [-4144547, -2802486, -1636519, -539080, 539080, 1636519, 2802486, 4144547],
    10: [-4512746, -3205429, -2076848, -1023256, 0, 1023256, 2076848, 3205429, 4512746],
}

FLAGSHIP_BOX_SPECS = {
    "xi": (9, 2, 1, 1, 3, True, 6000000),
    "chi4": (3, 2, 1, 4, 8, False, 70500000),
    "chi12": (1, 2, 1, 12, 24, False, 5702000000),
}

SWIN_BY_DEG = {5: (11, 2), 6: (11, 2), 7: (6, 1), 8: (6, 1), 9: (13, 2), 10: (7, 1)}


def _build_B_newton(max_d: int = 10):
    res = []
    for j in range(max_d + 1):
        num = [0]
        for k in range(j + 1):
            term = _zpoly_pow([1, 2], k * (k - 1) // 2)
            for m in range(max(1, k), j):
                term = _zpoly_mul(term, [1, 2 * m])
            w = comb(j, k) if ((j - k) & 1) == 0 else -comb(j, k)
            num = _zpoly_add(num, [w * c for c in term])
        if num == [0]:
            res.append((None, [(0, 0)], list(range(1, j))))
        else:
            p_j = 0
            while p_j < len(num) and num[p_j] == 0:
                p_j += 1
            assert 2 * p_j >= j
            res.append((p_j, [iv_int(v) for v in num[p_j:]], list(range(1, j))))
    return res


def _build_F_newton(max_d: int = 10):
    res = {}
    for r in range(max_d + 1):
        for s in range(max_d - r + 1):
            num = [0]
            for j in range(s + 1):
                k = r + j
                term = [1]
                for m in range(max(1, k), r + s):
                    term = _zpoly_mul(term, [1, 2 * m])
                w = comb(s, j) if ((s - j) & 1) == 0 else -comb(s, j)
                num = _zpoly_add(num, [w * c for c in term])
            if num == [0]:
                res[(r, s)] = (None, [(0, 0)], list(range(1, r + s)))
            else:
                p = 0
                while p < len(num) and num[p] == 0:
                    p += 1
                assert 2 * p >= s
                res[(r, s)] = (p, [iv_int(v) for v in num[p:]], list(range(1, r + s)))
    return res


def _build_T_iv(d: int, j: int, p_num: int, q_den: int) -> list[IV]:
    max_m = d * (d - 1) + d
    qd = q_den ** d
    pp = [p_num ** q for q in range(d + 1)]
    qp = [q_den ** (d - q) for q in range(d + 1)]
    cn = [0] * (max_m + 1)
    for k in range(j, d + 1):
        c2 = k * (k - 1) // 2
        ck = comb(d, k) * comb(k, j)
        for i in range(c2 + 1):
            ai = comb(c2, i) if (i & 1) == 0 else -comb(c2, i)
            for q in range(k + 1):
                bq = comb(k, q) if ((k - q) & 1) == 0 else -comb(k, q)
                cn[2 * i + q] += ck * ai * bq * pp[q] * qp[q]
    assert all(cn[m] == 0 for m in range(d - j))
    trimmed = _zpoly_trim(cn[d - j :])
    return [iv_rat(v, qd) for v in trimmed]


@lru_cache(None)
def _certify_u_bracket_iv(kern: str, n: int) -> tuple[int, int]:
    r_sc = 10 ** (IV_DIGS - 30)
    r_iv: IV = (-r_sc, r_sc)
    an, ad, cn, cd, _, is_xi, _ = FLAGSHIP_BOX_SPECS[kern]
    c_iv = iv_sr(cn, cd, IV_PI)
    a_iv = iv_rat(an, ad)

    def v1(u_sc: int) -> IV:
        u_iv = (u_sc, u_sc)
        x_iv = iv_mul(c_iv, iv_exp(iv_si(2, u_iv)))
        tx = iv_si(2, x_iv)
        if is_xi:
            w_iv = iv_div(iv_int(3), iv_sub(tx, iv_int(3)))
            inner = iv_sub(iv_sub(tx, a_iv), iv_si(2, w_iv))
        else:
            inner = iv_sub(tx, a_iv)
        return iv_add(iv_mul(u_iv, inner), iv_mul(iv_mul(u_iv, tx), r_iv))

    target = (2 * n + 1) * IV_SCALE
    lo, hi = IV_SCALE, 12 * IV_SCALE
    for _ in range(90):
        mid = (lo + hi) >> 1
        if v1(mid)[1] <= target:
            lo = mid
        else:
            hi = mid
    u_lo = lo
    lo2, hi2 = u_lo, 12 * IV_SCALE
    for _ in range(90):
        mid = (lo2 + hi2) >> 1
        if v1(mid)[0] >= target:
            hi2 = mid
        else:
            lo2 = mid
    u_hi = hi2
    assert v1(u_lo)[1] <= target and v1(u_hi)[0] >= target
    return (u_lo, u_hi)


def eval_hardened_tail_box(
    kern: str,
    d: int,
    n_lo: int,
    n_hi: int | None,
    B_NP,
    F_NP,
    T_cache,
    H_cache,
    mode: str = "baseline",
) -> dict | None:
    """Pure-integer `IV_SCALE = 10^44` certified tail-box evaluator.
    Modes:
      - `baseline`: exact `v3.38A` symmetric `c_r3 = c_reff^3/6` (`95/95` Lean parity).
      - `asym2`: `v3.40.0` `exp_negative_second_order` (`0 <= (1 - R + R^2/2) - exp(-R) <= R^3/6`
        on `t >= 0` with moment-expanded `(c_3 t^3 + (c_4 + c_5 s) t^4)^3/6`, `V^(4) > 0`
        giving `0 <= -R(t) <= c_3 |t|^3` on `t < 0`, and signed cancellation for even `r`).
      - `asym4`: alternating 4th-order `1 - R + R^2/2 - R^3/6 <= exp(-R) <= 1 - R + R^2/2 - R^3/6 + R^4/24`
        absorbing exact `-(c_3^3/6) t^9` into the Gaussian main polynomial and dropping `c_rem8` on `t < 0`.
    """
    OPS[f"tail_box_eval_{mode}"] += 1
    an, ad, cn, cd, zm, is_xi, C_tail = FLAGSHIP_BOX_SPECS[kern]
    s_num, s_den = SWIN_BY_DEG[d]
    r_sc = 10 ** (IV_DIGS - 30)
    r_iv: IV = (-r_sc, r_sc)
    u_lo_sc, _ = _certify_u_bracket_iv(kern, n_lo)
    c_iv = iv_sr(cn, cd, IV_PI)
    x_lo_min = iv_mul(c_iv, iv_exp((2 * u_lo_sc, 2 * u_lo_sc)))[0]
    xcap = max(20 * IV_SCALE, (280 * IV_SCALE) // zm)
    xc = min(x_lo_min, xcap)
    if x_lo_min <= 20 * IV_SCALE or (C_tail * (10 ** 30) * iv_pow((xc, xc), 4)[1]) > iv_exp(iv_si(zm, (xc, xc)))[0]:
        return None

    if n_hi is None:
        t_iv: IV = (0, iv_rat(1, 2 * n_lo + 1)[1])
        iu_iv: IV = (0, iv_inv((u_lo_sc, u_lo_sc))[1])
        ix_iv: IV = (0, iv_inv((x_lo_min, x_lo_min))[1])
        w_iv: IV = (
            (0, iv_div(iv_int(3), iv_sub(iv_si(2, (x_lo_min, x_lo_min)), iv_int(3)))[1]) if is_xi else (0, 0)
        )
    else:
        _, u_hi_sc = _certify_u_bracket_iv(kern, n_hi)
        x_hi_max = iv_mul(c_iv, iv_exp((2 * u_hi_sc, 2 * u_hi_sc)))[1]
        t_iv = (iv_rat(1, 2 * n_hi + 1)[0], iv_rat(1, 2 * n_lo + 1)[1])
        iu_iv = (iv_inv((u_hi_sc, u_hi_sc))[0], iv_inv((u_lo_sc, u_lo_sc))[1])
        ix_iv = (iv_inv((x_hi_max, x_hi_max))[0], iv_inv((x_lo_min, x_lo_min))[1])
        if is_xi:
            w_iv = (
                iv_div(iv_int(3), iv_sub(iv_si(2, (x_hi_max, x_hi_max)), iv_int(3)))[0],
                iv_div(iv_int(3), iv_sub(iv_si(2, (x_lo_min, x_lo_min)), iv_int(3)))[1],
            )
        else:
            w_iv = (0, 0)

    a_iv = iv_rat(an, ad)
    one = iv_int(1)
    rho = iv_sr(1, 2, iv_mul(iv_add(a_iv, iv_si(2, w_iv)), ix_iv))
    ww1 = iv_mul(w_iv, iv_add(one, w_iv))
    iu2 = iv_mul(iu_iv, iu_iv)
    iu3 = iv_mul(iu2, iu_iv)
    iu4 = iv_mul(iu2, iu2)

    q2 = iv_add(
        one,
        iv_add(
            iv_sr(1, 2, iu_iv),
            iv_add(iv_neg(iv_sr(1, 2, iv_mul(rho, iu_iv))), iv_add(iv_mul(ww1, ix_iv), r_iv)),
        ),
    )
    sig2_t = iv_div(iv_sr(1, 2, iv_mul(iu_iv, iv_sub(one, rho))), q2)
    sig2 = iv_mul(sig2_t, t_iv)
    sig_hi: IV = (0, iv_sqrt(sig2)[1])

    s4_hi = 4 * sig2[1]
    exp_s4_hi = _iv_exp_pt(s4_hi)[1]
    exp_corr_hi = IV_SCALE + _cl(((s4_hi + 1) >> 1) * exp_s4_hi, IV_SCALE)
    expm1_t: IV = (4 * sig2_t[0], _cl(4 * sig2_t[1] * exp_corr_hi, IV_SCALE))
    d2_t = iv_div(iv_sub(iv_int(2), expm1_t), iv_add(one, iv_si(2, t_iv)))
    if d2_t[0] <= 0:
        return None
    c_rat = iv_inv(d2_t)
    d2_iv = iv_mul(d2_t, t_iv)
    delta_iv = iv_sqrt(d2_iv)
    lam2_iv = iv_mul(sig2_t, c_rat)
    lam_iv = iv_sqrt(lam2_iv)

    op2w = iv_add(one, iv_si(2, w_iv))
    q3 = iv_add(
        one,
        iv_add(
            iv_sr(3, 2, iu_iv),
            iv_add(
                iv_sr(1, 4, iu2),
                iv_add(
                    iv_neg(iv_sr(1, 4, iv_mul(rho, iu2))),
                    iv_add(
                        iv_sr(3, 2, iv_mul(ww1, iv_mul(iu_iv, ix_iv))),
                        iv_add(iv_neg(iv_mul(iv_mul(ww1, op2w), ix_iv)), r_iv),
                    ),
                ),
            ),
        ),
    )
    w4p = iv_add(one, iv_add(iv_si(6, w_iv), iv_si(6, iv_mul(w_iv, w_iv))))
    q4 = iv_add(
        one,
        iv_add(
            iv_si(3, iu_iv),
            iv_add(
                iv_sr(7, 4, iu2),
                iv_add(
                    iv_sr(1, 8, iu3),
                    iv_add(
                        iv_neg(iv_sr(1, 8, iv_mul(rho, iu3))),
                        iv_add(
                            iv_sr(7, 4, iv_mul(ww1, iv_mul(iu2, ix_iv))),
                            iv_add(
                                iv_neg(iv_si(3, iv_mul(iv_mul(ww1, op2w), iv_mul(iu_iv, ix_iv)))),
                                iv_add(iv_mul(iv_mul(ww1, w4p), ix_iv), r_iv),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
    inv_sqx = iv_sqrt(ix_iv)
    sq_q2 = iv_sqrt(q2)
    q2_32 = iv_mul(q2, sq_q2)
    q2_sq = iv_mul(q2, q2)
    q2_52 = iv_mul(q2_sq, sq_q2)
    kap3 = iv_mul(iv_div(q3, q2_32), inv_sqx)
    kap4 = iv_mul(iv_div(q4, q2_sq), ix_iv)

    s_win = iv_rat(s_num, s_den)
    # Uniform scale-free certification that c4(n)*s_win / c3(n) <= 1 (valid on finite & semi-infinite boxes)
    ratio_c4s_c3 = iv_sr(1, 4, iv_mul(s_win, iv_mul(iv_div(q4, iv_mul(q3, sq_q2)), inv_sqx)))
    if mode != "baseline" and ratio_c4s_c3[1] > IV_SCALE:
        return None

    u_sig_hi = iv_sr(1, 2, iv_mul(iv_inv(sq_q2), inv_sqx))
    u_del_hi = iv_mul(s_win, u_sig_hi)
    dwin_hi = iv_mul(s_win, sig_hi)
    du_pos_hi = iv_mul(u_del_hi, iv_exp(dwin_hi))
    u_min_w = u_lo_sc - u_del_hi[1]
    if u_min_w <= 0:
        return None
    x_min_w = iv_mul(c_iv, iv_exp((2 * u_min_w, 2 * u_min_w)))
    xc2 = min(x_min_w[0], xcap)
    if x_min_w[0] < 20 * IV_SCALE or (C_tail * (10 ** 30) * iv_pow((xc2, xc2), 4)[1]) > iv_exp(iv_si(zm, (xc2, xc2)))[0]:
        return None

    w_max_w: IV = (
        (0, iv_div(iv_int(3), iv_sub(iv_si(2, (x_min_w[0], x_min_w[0])), iv_int(3)))[1]) if is_xi else (0, 0)
    )
    ww1_max_w = iv_mul(w_max_w, iv_add(one, w_max_w))
    w_mw2 = iv_mul(w_max_w, w_max_w)
    q5_x_hi = iv_add(
        one,
        iv_add(
            iv_si(5, iu_iv),
            iv_add(iv_sr(25, 4, iu2), iv_add(iv_sr(15, 8, iu3), iv_add(iv_sr(1, 16, iu4), (r_sc, r_sc)))),
        ),
    )
    m5_exp = iv_exp(iv_add(iv_si(5, dwin_hi), iv_si(2, du_pos_hi)))
    m5_main = iv_mul(m5_exp, q5_x_hi)
    if is_xi:
        w5pos_p = iv_add(one, iv_add(iv_si(6, w_max_w), iv_si(6, w_mw2)))
        t_w4 = iv_mul(iv_exp(iv_si(4, dwin_hi)), iv_si(5, iv_mul(iv_mul(ww1_max_w, w5pos_p), iv_mul(iu_iv, ix_iv))))
        t_w2 = iv_mul(iv_exp(iv_si(2, dwin_hi)), iv_sr(15, 8, iv_mul(ww1_max_w, iv_mul(iu3, ix_iv))))
        m5_num = iv_add(m5_main, iv_add(t_w4, t_w2))
    else:
        m5_num = m5_main
    m5_sig5_hi = iv_mul(iv_div(m5_num, q2_52), iv_mul(ix_iv, inv_sqx))

    k_eff_lo = iv_sub(one, iv_sr(1, 3, iv_mul(kap3, s_win)))
    sl_neg_lo = iv_sub(one, iv_sr(1, 2, iv_mul(kap3, s_win)))
    if k_eff_lo[0] <= 0 or sl_neg_lo[0] <= 0:
        return None

    max_t_len = max(len(T_cache[(d, 0, j)]) for j in range(d + 1))
    dpows = _pow_list_iv(delta_iv, max(max_t_len, 2 * d + 2))
    lpows = _pow_list_iv(lam_iv, 10)
    cpows = _pow_list_iv(c_rat, d + 2)
    swpows = _pow_list_iv(s_win, d + 10)

    kap3_sq = iv_mul(kap3, kap3)
    kap3_cu = iv_mul(kap3_sq, kap3)
    max_pd = 9 if mode == "asym4" else 6
    ck_s: list[IV] = [(0, 0)] * (max_pd + 1)
    ck_s[0] = iv_add(one, iv_add(iv_sr(-1, 8, kap4), iv_sr(15, 72, kap3_sq)))
    ck_s[1] = iv_neg(iv_mul(kap3, lpows[1]))
    ck_s[2] = iv_mul(iv_add(iv_neg(kap4), iv_sr(5, 2, kap3_sq)), lam2_iv)
    ck_s[3] = iv_sr(-4, 3, iv_mul(kap3, lpows[3]))
    ck_s[4] = iv_mul(iv_add(iv_sr(-2, 3, kap4), iv_sr(10, 3, kap3_sq)), lpows[4])
    ck_s[6] = iv_sr(8, 9, iv_mul(kap3_sq, lpows[6]))
    if mode == "asym4":
        ck_s[1] = iv_add(ck_s[1], iv_sr(-35, 24, iv_mul(kap3_cu, lpows[1])))
        ck_s[3] = iv_add(ck_s[3], iv_sr(-70, 9, iv_mul(kap3_cu, lpows[3])))
        ck_s[5] = iv_sr(-28, 3, iv_mul(kap3_cu, lpows[5]))
        ck_s[7] = iv_sr(-32, 9, iv_mul(kap3_cu, lpows[7]))
        ck_s[9] = iv_sr(-32, 81, iv_mul(kap3_cu, lpows[9]))

    beta_s: list[IV] = [(0, 0)] * (max_pd + 1)
    pds = (0, 1, 2, 3, 4, 5, 6, 7, 9) if mode == "asym4" else (0, 1, 2, 3, 4, 6)
    for pd in pds:
        for m, mult in S2F_9[pd].items():
            beta_s[m] = iv_add(beta_s[m], iv_si(mult, iv_mul(ck_s[pd], dpows[pd - m])))

    den_prod: list[IV] = [one]
    for m in range(1, d + 1):
        den_prod.append(iv_mul(den_prod[-1], iv_add(one, iv_si(2 * m, t_iv))))

    b_s: list[IV] = []
    for j in range(d + 1):
        pj, Nc_iv, dms = B_NP[j]
        if pj is None:
            b_s.append((0, 0))
        else:
            niv = iv_peval_nn(Nc_iv, t_iv)
            b_s.append(iv_mul(iv_div(niv, den_prod[len(dms)]), iv_mul(cpows[pj], dpows[2 * pj - j])))

    gamma_s: list[IV] = []
    for j in range(d + 1):
        acc: IV = (0, 0)
        for i in range(j + 1):
            if b_s[i] == (0, 0):
                continue
            m = j - i
            dq: IV = (0, 0)
            for u_idx in range(m, max_pd + 1):
                if u_idx - m <= i:
                    dq = iv_add(dq, iv_si(COMB_TBL[i][u_idx - m], iv_mul(beta_s[u_idx], dpows[u_idx - m])))
            acc = iv_add(acc, iv_si(COMB_TBL[j][i], iv_mul(b_s[i], dq)))
        gamma_s.append(acc)

    c3 = iv_sr(1, 6, (0, kap3[1]))
    c4 = iv_sr(1, 24, (0, kap4[1]))
    c5 = iv_sr(1, 120, (0, m5_sig5_hi[1]))
    c4_s = iv_mul(c4, s_win)
    c_reff = iv_add(c3, iv_add(c4_s, iv_mul(c5, swpows[2])))
    c_r3 = iv_sr(1, 6, iv_mul(c_reff, iv_mul(c_reff, c_reff)))
    c3_sq = iv_mul(c3, c3)
    c_r3_c3 = iv_sr(1, 6, iv_mul(c3_sq, c3))
    c_r4_neg = iv_sr(1, 24, iv_mul(c3_sq, c3_sq))
    c_rem5 = c5
    c_rem7 = iv_mul(c3, c4)
    c_rem8 = iv_add(
        iv_sr(1, 2, iv_mul(c4, c4)),
        iv_add(iv_mul(iv_add(c3, c4_s), c5), iv_sr(1, 2, iv_mul(iv_mul(c5, c5), swpows[2]))),
    )

    sc_pos = iv_mul(iv_si(2, iv_exp(iv_si(2, dwin_hi))), (0, lam_iv[1]))
    sc_neg = iv_si(2, (0, lam_iv[1]))
    sc_pos_pows = _pow_list_iv(sc_pos, d)
    sc_neg_pows = _pow_list_iv(sc_neg, d)
    inv_sq_k = iv_inv(iv_sqrt((k_eff_lo[0], k_eff_lo[0])))
    isk_pows = _pow_list_iv(inv_sq_k, d + 16)
    sw2 = swpows[2]
    c3h = iv_sr(1, 2, c3_sq)

    def _pexp_ub(inv_a_pows: list[IV], m: int) -> int:
        tot = 0
        mf = FACT_TBL[m]
        for j in range(m + 1):
            tot += iv_mul(iv_si(mf // FACT_TBL[j], swpows[j]), inv_a_pows[m - j + 1])[1]
        return tot

    an_lo = s_win[0]
    aW_lo = iv_mul(s_win, (sl_neg_lo[0], sl_neg_lo[0]))[0]
    inv_an_pows = _pow_list_iv(iv_inv((an_lo, an_lo)), d + 12)
    inv_aW_pows = _pow_list_iv(iv_inv((aW_lo, aW_lo)), d + 4)
    pn_ = iv_mul(IV_INV_SQRT_2PI, iv_exp(iv_neg(iv_sr(1, 2, sw2))))
    pW_ = iv_mul(IV_INV_SQRT_2PI, iv_exp(iv_neg(iv_sr(1, 2, iv_mul((k_eff_lo[0], k_eff_lo[0]), sw2)))))

    dR_pos_s = iv_add(c4_s, iv_mul(c5, swpows[2]))
    poly_diff_pos = iv_sr(
        1, 6, iv_add(iv_si(3, c3_sq), iv_add(iv_si(3, iv_mul(c3, dR_pos_s)), iv_mul(dR_pos_s, dR_pos_s)))
    )
    c_r3_diff_neg = iv_sr(1, 2, iv_mul(c3_sq, c4))
    u45 = iv_add(c4, iv_mul(c5, s_win))
    u45_2 = iv_mul(u45, u45)
    u45_3 = iv_mul(u45_2, u45)
    u45_4 = iv_mul(u45_2, u45_2)
    c3_4 = iv_mul(c3_sq, c3_sq)

    J_err: list[int] = []
    J_parts: list[tuple[int, int, int, int, int]] = []  # (c5, c78_cross, exp_rem, eG, eW)
    for r in range(d + 1):
        t5 = iv_mul(c_rem5, STD_ABS_MOM_IV[r + 5])
        t78 = iv_add(iv_mul(c_rem7, STD_ABS_MOM_IV[r + 7]), iv_mul(c_rem8, STD_ABS_MOM_IV[r + 8]))
        crem = iv_add(t5, t78)
        m9 = STD_ABS_MOM_IV[r + 9]
        if mode == "baseline":
            t_cr3_pos = iv_mul(c_r3, m9)
            t_cr3_neg = iv_mul(t_cr3_pos, isk_pows[r + 10])
            ein = (
                iv_sr(1, 2, iv_mul(sc_pos_pows[r], iv_add(crem, t_cr3_pos)))[1]
                + iv_sr(1, 2, iv_mul(sc_neg_pows[r], iv_add(crem, t_cr3_neg)))[1]
            )
            p_c5 = iv_sr(1, 2, iv_mul(sc_pos_pows[r], t5))[1] + iv_sr(1, 2, iv_mul(sc_neg_pows[r], t5))[1]
            p_c78 = iv_sr(1, 2, iv_mul(sc_pos_pows[r], t78))[1] + iv_sr(1, 2, iv_mul(sc_neg_pows[r], t78))[1]
            p_erem = iv_sr(1, 2, iv_mul(sc_pos_pows[r], t_cr3_pos))[1] + iv_sr(1, 2, iv_mul(sc_neg_pows[r], t_cr3_neg))[1]
        elif mode == "asym2":
            t_cr3_pos = iv_sr(
                1,
                6,
                iv_add(
                    iv_mul(iv_mul(c3_sq, c3), m9),
                    iv_add(
                        iv_si(3, iv_mul(iv_mul(c3_sq, u45), STD_ABS_MOM_IV[r + 10])),
                        iv_add(
                            iv_si(3, iv_mul(iv_mul(c3, u45_2), STD_ABS_MOM_IV[r + 11])),
                            iv_mul(u45_3, STD_ABS_MOM_IV[r + 12]),
                        ),
                    ),
                ),
            )
            t_cr3_neg = iv_mul(iv_mul(c_r3_c3, m9), isk_pows[r + 10])
            e_crem = iv_sr(1, 2, iv_mul(sc_pos_pows[r], crem))[1] + iv_sr(1, 2, iv_mul(sc_neg_pows[r], crem))[1]
            e_p = iv_sr(1, 2, iv_mul(sc_pos_pows[r], t_cr3_pos))[1]
            e_n = iv_sr(1, 2, iv_mul(sc_neg_pows[r], t_cr3_neg))[1]
            p_erem = max(e_p, e_n) if (r % 2 == 0) else (e_p + e_n)
            ein = e_crem + p_erem
            p_c5 = iv_sr(1, 2, iv_mul(sc_pos_pows[r], t5))[1] + iv_sr(1, 2, iv_mul(sc_neg_pows[r], t5))[1]
            p_c78 = iv_sr(1, 2, iv_mul(sc_pos_pows[r], t78))[1] + iv_sr(1, 2, iv_mul(sc_neg_pows[r], t78))[1]
        else:  # asym4
            t_cr4_pos = iv_sr(
                1,
                24,
                iv_add(
                    iv_mul(c3_4, STD_ABS_MOM_IV[r + 12]),
                    iv_add(
                        iv_si(4, iv_mul(iv_mul(iv_mul(c3_sq, c3), u45), STD_ABS_MOM_IV[r + 13])),
                        iv_add(
                            iv_si(6, iv_mul(iv_mul(c3_sq, u45_2), STD_ABS_MOM_IV[r + 14])),
                            iv_add(
                                iv_si(4, iv_mul(iv_mul(c3, u45_3), STD_ABS_MOM_IV[r + 15])),
                                iv_mul(u45_4, STD_ABS_MOM_IV[r + 16]),
                            ),
                        ),
                    ),
                ),
            )
            t_cr4_neg = iv_mul(iv_mul(c_r4_neg, STD_ABS_MOM_IV[r + 12]), isk_pows[r + 13])
            t_r3d_pos = iv_add(
                iv_mul(iv_mul(c4, poly_diff_pos), STD_ABS_MOM_IV[r + 10]),
                iv_mul(iv_mul(c5, poly_diff_pos), STD_ABS_MOM_IV[r + 11]),
            )
            t_r3d_neg = iv_mul(c_r3_diff_neg, STD_ABS_MOM_IV[r + 10])
            t7_neg = iv_mul(c_rem7, STD_ABS_MOM_IV[r + 7])
            crem_neg = iv_add(t5, t7_neg)
            ein = (
                iv_sr(1, 2, iv_mul(sc_pos_pows[r], iv_add(crem, iv_add(t_r3d_pos, t_cr4_pos))))[1]
                + iv_sr(1, 2, iv_mul(sc_neg_pows[r], iv_add(crem_neg, iv_add(t_r3d_neg, t_cr4_neg))))[1]
            )
            p_c5 = iv_sr(1, 2, iv_mul(sc_pos_pows[r], t5))[1] + iv_sr(1, 2, iv_mul(sc_neg_pows[r], t5))[1]
            p_c78 = (
                iv_sr(1, 2, iv_mul(sc_pos_pows[r], iv_add(t78, t_r3d_pos)))[1]
                + iv_sr(1, 2, iv_mul(sc_neg_pows[r], iv_add(t7_neg, t_r3d_neg)))[1]
            )
            p_erem = (
                iv_sr(1, 2, iv_mul(sc_pos_pows[r], t_cr4_pos))[1]
                + iv_sr(1, 2, iv_mul(sc_neg_pows[r], t_cr4_neg))[1]
            )

        adim = iv_si(2 * r, sig_hi)
        ap_lo = iv_sub(s_win, adim)[0]
        if ap_lo <= 0:
            return None
        inv_ap_pows = _pow_list_iv(iv_inv((ap_lo, ap_lo)), r + 12)
        pp_ = iv_mul(IV_INV_SQRT_2PI, iv_exp(iv_sub(iv_mul(adim, s_win), iv_sr(1, 2, sw2))))
        s2lr = sc_neg_pows[r]
        gp = (
            _pexp_ub(inv_ap_pows, r)
            + iv_mul(c3, (0, _pexp_ub(inv_ap_pows, r + 3)))[1]
            + iv_mul(c4, (0, _pexp_ub(inv_ap_pows, r + 4)))[1]
            + iv_mul(c3h, (0, _pexp_ub(inv_ap_pows, r + 6)))[1]
        )
        gn = (
            _pexp_ub(inv_an_pows, r)
            + iv_mul(c3, (0, _pexp_ub(inv_an_pows, r + 3)))[1]
            + iv_mul(c4, (0, _pexp_ub(inv_an_pows, r + 4)))[1]
            + iv_mul(c3h, (0, _pexp_ub(inv_an_pows, r + 6)))[1]
        )
        if mode == "asym4":
            gp += iv_mul(c_r3_c3, (0, _pexp_ub(inv_ap_pows, r + 9)))[1]
            gn += iv_mul(c_r3_c3, (0, _pexp_ub(inv_an_pows, r + 9)))[1]
        eG = iv_mul(s2lr, (0, iv_mul(pp_, (0, gp))[1] + iv_mul(pn_, (0, gn))[1]))[1]
        eW = iv_mul(
            s2lr, (0, iv_mul(pp_, (0, _pexp_ub(inv_ap_pows, r)))[1] + iv_mul(pW_, (0, _pexp_ub(inv_aW_pows, r)))[1])
        )[1]
        J_err.append(ein + eG + eW)
        J_parts.append((p_c5, p_c78, p_erem, eG, eW))

    oma_hi = iv_si(2, iv_mul(lam2_iv, delta_iv))[1]
    oma_pows = _pow_list_iv((0, oma_hi), d)
    leib_tbl: list[list[int]] = []
    for r in range(d + 1):
        row_l: list[int] = []
        F_r: list[int] = []
        for i in range(d - r + 1):
            pf, Mc_iv, dms = F_NP[(r, i)]
            if pf is None:
                F_r.append(0)
            else:
                niv = iv_peval_nn(Mc_iv, t_iv)
                F_r.append(iv_abs_max(iv_mul(iv_div(niv, den_prod[len(dms)]), iv_mul(cpows[pf], dpows[2 * pf - i]))))
        for s in range(d - r + 1):
            lub = 0
            for i in range(s + 1):
                lub += COMB_TBL[s][i] * _cl(F_r[i] * oma_pows[s - i][1], IV_SCALE)
            row_l.append(lub)
        leib_tbl.append(row_l)

    wppm = -1
    worst_info: dict | None = None
    for idx, (pn, hv) in enumerate(zip(RAT_TEST_NUMS[d], H_cache[d])):
        pm: IV = (0, 0)
        for j in range(d + 1):
            pm = iv_add(pm, iv_mul(gamma_s[j], iv_peval_pows(T_cache[(d, idx, j)], dpows)))
        ax = iv_rat(abs(pn), RAT_TEST_DEN)
        dx1 = iv_add(one, iv_mul((0, delta_iv[1]), ax))
        ax_pows = _pow_list_iv(ax, d)
        dx1_pows = _pow_list_iv(dx1, d)
        perr = 0
        ch_tot = [0, 0, 0, 0, 0]
        for r in range(d + 1):
            Aub = 0
            row_l = leib_tbl[r]
            for s in range(d - r + 1):
                term_s = _cl(dx1_pows[s][1] * _cl(ax_pows[d - r - s][1] * row_l[s], IV_SCALE), IV_SCALE)
                Aub += COMB_TBL[d - r][s] * term_s
            Ar = COMB_TBL[d][r] * _cl(dx1_pows[r][1] * Aub, IV_SCALE)
            perr += _cl(Ar * J_err[r], IV_SCALE)
            for ci in range(5):
                ch_tot[ci] += _cl(Ar * J_parts[r][ci], IV_SCALE)
        if hv[0] > 0:
            if pm[0] <= 0:
                return None
            ppm = _cl(perr * 1000000, pm[0])
        else:
            if pm[1] >= 0:
                return None
            ppm = _cl(perr * 1000000, -pm[1])
        if ppm > wppm:
            wppm = ppm
            ch_sum = max(1, sum(ch_tot))
            worst_info = {
                "worst_node_x": qpair(Fraction(pn, RAT_TEST_DEN)),
                "computed_ppm": ppm,
                "channel_share_pct": {
                    "c5_M5_fifth_deriv": qpair(Fraction(ch_tot[0] * 100, ch_sum)),
                    "c7_c8_cross_terms": qpair(Fraction(ch_tot[1] * 100, ch_sum)),
                    "exp_remainder": qpair(Fraction(ch_tot[2] * 100, ch_sum)),
                    "eG_gaussian_outer_tail": qpair(Fraction(ch_tot[3] * 100, ch_sum)),
                    "eW_laplace_outer_tail": qpair(Fraction(ch_tot[4] * 100, ch_sum)),
                },
            }
    return worst_info


def parse_lean_95box_table() -> list[dict]:
    src = (RH_RESEARCH / "GRH19bUnconditionalTailD5To10DischargeBridge.lean").read_text(encoding="utf-8")
    rows = re.findall(r"⟨\.(xi|chi4|chi12), (\d+), (\d+), (\d+), \[(.*?)\]⟩", src)
    assert len(rows) == 18
    out = []
    for kern, d_s, n0_s, ninf_s, bs in rows:
        boxes = [
            {"nLo": int(a), "nHi": int(b), "worstErrOverMarginPpm": int(p)}
            for a, b, p in re.findall(r"⟨(\d+), (\d+), (\d+)⟩", bs)
        ]
        out.append(
            {
                "kernel": kern,
                "deg": int(d_s),
                "n0Tight": int(n0_s),
                "nInfSingleBox": int(ninf_s),
                "boxes": boxes,
            }
        )
    assert sum(len(r["boxes"]) for r in out) == 95
    return out


# ============================================================================
# SECTION 4: TRACK A.1 — 95-BOX ASYMMETRIC COMPRESSION & d=9,10 ZERO-GAP FRONT
# ============================================================================


def run_track_a1() -> dict:
    partitions_18 = parse_lean_95box_table()
    B_NP = _build_B_newton(10)
    F_NP = _build_F_newton(10)
    T_cache = {}
    H_cache = {}
    for d in range(5, 11):
        hc = hermite_coeffs_int(d)
        H_cache[d] = []
        for idx, pn in enumerate(RAT_TEST_NUMS[d]):
            xp = _pow_list_iv(iv_rat(pn, RAT_TEST_DEN), d)
            H_cache[d].append(iv_peval_pows([iv_int(v) for v in hc], xp))
            for j in range(d + 1):
                T_cache[(d, idx, j)] = _build_T_iv(d, j, pn, RAT_TEST_DEN)

    # 1. Exact 95/95 baseline parity + asym2 + asym4 evaluation across all 18 families
    exact_95_matches = 0
    max_95_diff = 0
    family_rows = []
    tot_boxes_orig = 0
    tot_boxes_asym2_same_n0 = 0
    tot_boxes_asym4_same_n0 = 0

    for part in partitions_18:
        kern = part["kernel"]
        d = part["deg"]
        n0 = part["n0Tight"]
        ninf_orig = part["nInfSingleBox"]
        tot_boxes_orig += len(part["boxes"])

        # Verify every single one of the original Lean boxes (exact 0 ppm diff!)
        for bx in part["boxes"]:
            is_inf = bx["nLo"] == ninf_orig and bx["nHi"] == ninf_orig
            info_b = eval_hardened_tail_box(
                kern, d, bx["nLo"], None if is_inf else bx["nHi"], B_NP, F_NP, T_cache, H_cache, "baseline"
            )
            assert info_b is not None
            diff = abs(info_b["computed_ppm"] - bx["worstErrOverMarginPpm"])
            max_95_diff = max(max_95_diff, diff)
            if diff == 0:
                exact_95_matches += 1

        # Compare baseline vs asym2 vs asym4 on first finite box AND semi-infinite box
        b0 = part["boxes"][0]
        r_b0_base = eval_hardened_tail_box(kern, d, b0["nLo"], b0["nHi"], B_NP, F_NP, T_cache, H_cache, "baseline")
        r_b0_a2 = eval_hardened_tail_box(kern, d, b0["nLo"], b0["nHi"], B_NP, F_NP, T_cache, H_cache, "asym2")
        r_b0_a4 = eval_hardened_tail_box(kern, d, b0["nLo"], b0["nHi"], B_NP, F_NP, T_cache, H_cache, "asym4")
        assert r_b0_base and r_b0_a2 and r_b0_a4

        r_inf_base = eval_hardened_tail_box(kern, d, ninf_orig, None, B_NP, F_NP, T_cache, H_cache, "baseline")
        r_inf_a2 = eval_hardened_tail_box(kern, d, ninf_orig, None, B_NP, F_NP, T_cache, H_cache, "asym2")
        r_inf_a4 = eval_hardened_tail_box(kern, d, ninf_orig, None, B_NP, F_NP, T_cache, H_cache, "asym4")
        assert r_inf_base and r_inf_a2 and r_inf_a4

        # Binary search tightened n0Tight (singleton [n, n] < 10^6) and tightened nInfSingleBox ([n, inf) < 10^6)
        def find_n0(mode: str) -> int:
            lo, hi = 40, n0
            while lo + 1 < hi:
                mid = (lo + hi) // 2
                res = eval_hardened_tail_box(kern, d, mid, mid, B_NP, F_NP, T_cache, H_cache, mode)
                if res is not None and res["computed_ppm"] < 1000000:
                    hi = mid
                else:
                    lo = mid
            return hi

        def pack_tail_from(start_n: int, mode: str) -> tuple[int, list[dict]]:
            res_s = eval_hardened_tail_box(kern, d, start_n, None, B_NP, F_NP, T_cache, H_cache, mode)
            if res_s is not None and res_s["computed_ppm"] < 1000000:
                return start_n, [{"nLo": start_n, "nHi": "infinity", "ppm": res_s["computed_ppm"]}]
            lo, hi = start_n, ninf_orig
            while lo + 1 < hi:
                mid = (lo + hi) // 2
                rm = eval_hardened_tail_box(kern, d, mid, None, B_NP, F_NP, T_cache, H_cache, mode)
                if rm is not None and rm["computed_ppm"] < 1000000:
                    hi = mid
                else:
                    lo = mid
            ninf_new = hi
            boxes_out = []
            cur = start_n
            while cur < ninf_new:
                r_all = eval_hardened_tail_box(kern, d, cur, ninf_new, B_NP, F_NP, T_cache, H_cache, mode)
                if r_all is not None and r_all["computed_ppm"] < 1000000:
                    boxes_out.append({"nLo": cur, "nHi": ninf_new, "ppm": r_all["computed_ppm"]})
                    cur = ninf_new
                    break
                lo2, hi2 = cur, ninf_new
                while lo2 + 1 < hi2:
                    mid = (lo2 + hi2) // 2
                    rm = eval_hardened_tail_box(kern, d, cur, mid, B_NP, F_NP, T_cache, H_cache, mode)
                    if rm is not None and rm["computed_ppm"] < 1000000:
                        lo2 = mid
                    else:
                        hi2 = mid
                r_best = eval_hardened_tail_box(kern, d, cur, lo2, B_NP, F_NP, T_cache, H_cache, mode)
                assert r_best is not None and r_best["computed_ppm"] < 1000000
                boxes_out.append({"nLo": cur, "nHi": lo2, "ppm": r_best["computed_ppm"]})
                cur = lo2
            r_inf = eval_hardened_tail_box(kern, d, ninf_new, None, B_NP, F_NP, T_cache, H_cache, mode)
            assert r_inf is not None and r_inf["computed_ppm"] < 1000000
            boxes_out.append({"nLo": ninf_new, "nHi": "infinity", "ppm": r_inf["computed_ppm"]})
            return ninf_new, boxes_out

        n0_a2 = find_n0("asym2")
        n0_a4 = find_n0("asym4")
        ninf_a2, boxes_a2 = pack_tail_from(n0, "asym2")
        ninf_a4, boxes_a4 = pack_tail_from(n0, "asym4")
        tot_boxes_asym2_same_n0 += len(boxes_a2)
        tot_boxes_asym4_same_n0 += len(boxes_a4)

        drop2_b0 = Fraction((r_b0_base["computed_ppm"] - r_b0_a2["computed_ppm"]) * 100, r_b0_base["computed_ppm"])
        drop4_b0 = Fraction((r_b0_base["computed_ppm"] - r_b0_a4["computed_ppm"]) * 100, r_b0_base["computed_ppm"])
        drop2_inf = Fraction((r_inf_base["computed_ppm"] - r_inf_a2["computed_ppm"]) * 100, r_inf_base["computed_ppm"])
        drop4_inf = Fraction((r_inf_base["computed_ppm"] - r_inf_a4["computed_ppm"]) * 100, r_inf_base["computed_ppm"])

        family_rows.append(
            {
                "kernel": kern,
                "deg": d,
                "n0Tight_orig": n0,
                "n0Tight_asym2": n0_a2,
                "n0Tight_asym4": n0_a4,
                "n0_drop_pct_asym4": qpair(Fraction((n0 - n0_a4) * 100, n0)),
                "nInf_orig": ninf_orig,
                "nInf_asym2": ninf_a2,
                "nInf_asym4": ninf_a4,
                "box_count_orig": len(part["boxes"]),
                "box_count_asym2_from_orig_n0": len(boxes_a2),
                "box_count_asym4_from_orig_n0": len(boxes_a4),
                "first_box_interval": [b0["nLo"], b0["nHi"]],
                "first_box_ppm_baseline": r_b0_base["computed_ppm"],
                "first_box_ppm_asym2": r_b0_a2["computed_ppm"],
                "first_box_ppm_asym4": r_b0_a4["computed_ppm"],
                "first_box_drop_pct_asym2": qpair(drop2_b0),
                "first_box_drop_pct_asym4": qpair(drop4_b0),
                "first_box_channels_baseline": r_b0_base["channel_share_pct"],
                "first_box_channels_asym2": r_b0_a2["channel_share_pct"],
                "first_box_channels_asym4": r_b0_a4["channel_share_pct"],
                "inf_box_ppm_baseline": r_inf_base["computed_ppm"],
                "inf_box_ppm_asym2": r_inf_a2["computed_ppm"],
                "inf_box_ppm_asym4": r_inf_a4["computed_ppm"],
                "inf_box_drop_pct_asym2": qpair(drop2_inf),
                "inf_box_drop_pct_asym4": qpair(drop4_inf),
                "compressed_boxes_asym4": boxes_a4,
            }
        )

    assert exact_95_matches == 95 and max_95_diff == 0

    # 2. Pure-Q adaptive/ternary-optimized Tschirnhaus IVT box covers for d = 9 and d = 10
    #    (plus exact parity check of v3.40.0's 36 boxes for d = 6..8!)
    gams = {}
    quad_checks = {}
    for kern in ("xi", "chi4", "chi12"):
        g_main = compute_prefix_moments_dec(kern, 2615, n_pts=1300, u_max_str="5.8", prec=80)
        g_ref = compute_prefix_moments_dec(kern, 2615, n_pts=1000, u_max_str="5.6", prec=80)
        with localcontext() as ctx:
            ctx.prec = 80
            rel_err = max(abs(a - b) / abs(a) for a, b in zip(g_main, g_ref))
        assert rel_err < Decimal("1e-50")
        gams[kern] = g_main
        quad_checks[kern] = dec_to_qpair(rel_err)

    S_INT = 10 ** 12
    S_DEC = Decimal(S_INT)
    Q_IVT = 1000000
    Q_DEC = Decimal(Q_IVT)

    def dec_round_int(x: Decimal) -> int:
        return int(x.to_integral_value(rounding="ROUND_HALF_EVEN"))

    # Verify v3.40.0 d=6..8 front boxes (36 boxes) directly from GRH19bTschirnhausD6To8ZeroGap.lean
    lean_d68_src = (RH_RESEARCH / "GRH19bStieltjesJacobi" / "GRH19bTschirnhausD6To8ZeroGap.lean").read_text(
        encoding="utf-8"
    )
    v340_front_count = len(re.findall(r"⟨\d+, \d+, \[", lean_d68_src))
    assert v340_front_count == 36

    n0_orig_map = {(r["deg"], r["kernel"]): r["n0Tight_orig"] for r in family_rows}
    n0_a2_map = {(r["deg"], r["kernel"]): r["n0Tight_asym2"] for r in family_rows}
    n0_a4_map = {(r["deg"], r["kernel"]): r["n0Tight_asym4"] for r in family_rows}

    d9_d10_front = []
    tot_d9_d10_v338_style = 0
    tot_d9_d10_optimized = 0
    tot_d9_d10_integers = 0
    for d in (9, 10):
        h_ext = [dec_round_int(r * Q_DEC) for r in hermite_roots_dec(d - 1, 50)]
        h_max_r = max(abs(r) for r in hermite_roots_dec(d, 50))
        h_out = dec_round_int((h_max_r + Decimal(2)) * Q_DEC)
        h_nodes = [-h_out] + h_ext + [h_out]

        kern_entries = []
        for kern in ("xi", "chi4", "chi12"):
            n_end = n0_orig_map[(d, kern)]
            polys = [tschirnhaus_direct_from_gam(gams[kern], d, n, prec=72) for n in range(n_end + 1)]

            def build_box(lo_n: int, hi_n: int) -> list[tuple[int, int]]:
                b = []
                for j in range(d + 1):
                    lv = min(polys[m][j] for m in range(lo_n, hi_n + 1))
                    hv = max(polys[m][j] for m in range(lo_n, hi_n + 1))
                    b.append((floor(lv * S_DEC) - 4, ceil(hv * S_DEC) + 4))
                return b

            def adapt_nodes(box: list[tuple[int, int]]) -> list[int]:
                with localcontext() as ctx:
                    ctx.prec = 48
                    mid_c = [Decimal(lo + hi) / (Decimal(2) * S_DEC) for lo, hi in box]
                    dc = [Decimal(i) * mid_c[i] for i in range(1, d + 1)]
                    ext = poly_roots_dec(dc, 40)
                out_r = dec_round_int((max(abs(r) for r in ext) + Decimal("2.5")) * Q_DEC)
                return [-out_r] + [dec_round_int(r * Q_DEC) for r in ext] + [out_r]

            def opt_nodes(box: list[tuple[int, int]], init_nodes: list[int]) -> list[int]:
                """Pure-integer ternary search optimizing each interior IVT node for widest margin."""
                nodes = list(init_nodes)
                for j in range(1, d):
                    want_pos = (d - j) % 2 == 0
                    lo, hi = nodes[j - 1] + 1000, nodes[j + 1] - 1000

                    def score(p: int) -> int:
                        lv = 0
                        hv = 0
                        for m in range(d + 1):
                            w = (p ** m) * (Q_IVT ** (d - m))
                            if w >= 0:
                                lv += box[m][0] * w
                                hv += box[m][1] * w
                            else:
                                lv += box[m][1] * w
                                hv += box[m][0] * w
                        return lv if want_pos else -hv

                    for _ in range(28):
                        m1 = lo + (hi - lo) // 3
                        m2 = hi - (hi - lo) // 3
                        if score(m1) < score(m2):
                            lo = m1
                        else:
                            hi = m2
                    best_p = (lo + hi) // 2
                    if score(best_p) > score(nodes[j]):
                        nodes[j] = best_p
                return nodes

            def pack_cover(limit_n: int, use_opt: bool) -> list[dict]:
                out_b = []
                cur = 0
                while cur <= limit_n:
                    def try_r(hi_n: int):
                        b = build_box(cur, hi_n)
                        if check_poly_box_ivt(d, b, h_nodes, Q_IVT):
                            return True, b, h_nodes, "hermite"
                        an = adapt_nodes(b)
                        if check_poly_box_ivt(d, b, an, Q_IVT):
                            return True, b, an, "adaptive"
                        if use_opt:
                            on = opt_nodes(b, an)
                            if check_poly_box_ivt(d, b, on, Q_IVT):
                                return True, b, on, "ternary_opt"
                        return False, b, an, "fail"

                    ok_all, b_all, nd_all, mode_all = try_r(limit_n)
                    if ok_all:
                        best_hi, best_b, best_nd, best_mode = limit_n, b_all, nd_all, mode_all
                    else:
                        lo_b, hi_b = cur, limit_n
                        while lo_b + 1 < hi_b:
                            mid = (lo_b + hi_b) // 2
                            if try_r(mid)[0]:
                                lo_b = mid
                            else:
                                hi_b = mid
                        best_hi = lo_b
                        ok_best, best_b, best_nd, best_mode = try_r(best_hi)
                        assert ok_best
                    for m in range(cur, best_hi + 1):
                        for j in range(d + 1):
                            sv = polys[m][j] * S_DEC
                            assert Decimal(best_b[j][0]) <= sv <= Decimal(best_b[j][1])
                    out_b.append(
                        {
                            "n_lo": cur,
                            "n_hi": best_hi,
                            "node_mode": best_mode,
                            "p_nodes_Q1e6": best_nd,
                            "coeff_boxes_S1e12": [[a, b] for a, b in best_b],
                        }
                    )
                    cur = best_hi + 1
                assert out_b[0]["n_lo"] == 0 and out_b[-1]["n_hi"] == limit_n
                assert all(out_b[i]["n_hi"] + 1 == out_b[i + 1]["n_lo"] for i in range(len(out_b) - 1))
                return out_b

            b_v338 = pack_cover(n_end, False)
            b_opt = pack_cover(n_end, True)
            b_opt_a2 = pack_cover(n0_a2_map[(d, kern)], True)
            b_opt_a4 = pack_cover(n0_a4_map[(d, kern)], True)

            tot_d9_d10_v338_style += len(b_v338)
            tot_d9_d10_optimized += len(b_opt)
            tot_d9_d10_integers += n_end + 1

            kern_entries.append(
                {
                    "kernel": kern,
                    "n0Tight_orig": n_end,
                    "n0Tight_asym2": n0_a2_map[(d, kern)],
                    "n0Tight_asym4": n0_a4_map[(d, kern)],
                    "box_count_v338_adaptive": len(b_v338),
                    "box_count_optimized_orig_n0": len(b_opt),
                    "box_count_optimized_asym2_n0": len(b_opt_a2),
                    "box_count_optimized_asym4_n0": len(b_opt_a4),
                    "intervals_optimized": [[b["n_lo"], b["n_hi"]] for b in b_opt],
                    "boxes_optimized": b_opt,
                }
            )
        d9_d10_front.append(
            {
                "deg": d,
                "total_boxes_v338_adaptive": sum(k["box_count_v338_adaptive"] for k in kern_entries),
                "total_boxes_optimized_orig_n0": sum(k["box_count_optimized_orig_n0"] for k in kern_entries),
                "total_boxes_optimized_asym4_n0": sum(k["box_count_optimized_asym4_n0"] for k in kern_entries),
                "total_integers_orig_n0": sum(k["n0Tight_orig"] + 1 for k in kern_entries),
                "kernels": kern_entries,
            }
        )

    drops_a2 = [Fraction(*r["first_box_drop_pct_asym2"]) for r in family_rows]
    drops_a4 = [Fraction(*r["first_box_drop_pct_asym4"]) for r in family_rows]

    return {
        "tail_95box_exact_parity_count": exact_95_matches,
        "tail_95box_max_ppm_diff": max_95_diff,
        "v340_d6_to_d8_front_box_count_verified": v340_front_count,
        "prefix_moment_quad_crosscheck_1300_vs_1000": quad_checks,
        "families_18_asymmetric_compression": family_rows,
        "d9_d10_zero_gap_front_covers": d9_d10_front,
        "summary": {
            "total_tail_boxes_orig": tot_boxes_orig,
            "total_tail_boxes_asym2_from_orig_n0": tot_boxes_asym2_same_n0,
            "total_tail_boxes_asym4_from_orig_n0": tot_boxes_asym4_same_n0,
            "min_first_box_perr_drop_pct_asym2": qpair(min(drops_a2)),
            "max_first_box_perr_drop_pct_asym2": qpair(max(drops_a2)),
            "min_first_box_perr_drop_pct_asym4": qpair(min(drops_a4)),
            "max_first_box_perr_drop_pct_asym4": qpair(max(drops_a4)),
            "all_18_families_collapse_to_2_boxes_under_asym4": all(
                r["box_count_asym4_from_orig_n0"] == 2 for r in family_rows
            ),
            "d9_d10_boxes_v338_style": tot_d9_d10_v338_style,
            "d9_d10_boxes_optimized_orig_n0": tot_d9_d10_optimized,
            "d9_d10_boxes_saved": tot_d9_d10_v338_style - tot_d9_d10_optimized,
            "d9_d10_integers_covered": tot_d9_d10_integers,
            "full_d5_to_d10_front_boxes_with_d5Hull_and_v340_d6_8": 1 + 36 + tot_d9_d10_optimized,
        },
    }


# ============================================================================
# SECTION 5: TRACK A.2 — UNIFORM ALL-DEGREE `R + 2S < 1/sqrt(d)` ENCLOSURE
# ============================================================================


def run_track_a2() -> dict:
    # Dual-grid accuracy check at toughest point (xi, n = 6912, d = 12)
    r180, _ = gamma_block_dec("xi", 6912, 12, n_pts=180, prec=90)
    r240, _ = gamma_block_dec("xi", 6912, 12, n_pts=240, prec=90)
    with localcontext() as ctx:
        ctx.prec = 90
        quad_err = max(abs(a - b) / abs(b) for a, b in zip(r180, r240))
    assert quad_err < Decimal("1e-65")

    degrees = [5, 6, 7, 8, 9, 10, 12]
    kernels = ("xi", "chi4", "chi12")
    mults = (
        Fraction(1, 4),
        Fraction(2, 5),
        Fraction(3, 5),
        Fraction(1, 1),
        Fraction(3, 2),
        Fraction(2, 1),
        Fraction(4, 1),
    )

    grid_rows = []
    onset_rows = []
    fact_asymptotic_rows = []
    rat24_scale = Decimal(10 ** 24)

    # 1. Exact factRead asymptotic law across d in {5, 6, 7, 8, 9, 10, 12, 16}
    for d in (5, 6, 7, 8, 9, 10, 12, 16):
        n_big = 100 * d * d * d
        fT = fact_read_coeffs_dec(True, d, n_big, prec=90)
        fT_ts = tschirnhaus_normalize_monic_dec(fT, d, prec=90)
        dj, ej2, ok = stieltjes_derivative_jacobi(fT_ts, prec=85)
        assert ok
        with localcontext() as ctx:
            ctx.prec = 80
            sn = Decimal(n_big).sqrt()
            R_f = max(abs(x) for x in dj)
            S_f = max(abs(ej2[k].sqrt() - Decimal(k + 1).sqrt()) for k in range(d - 1))
            fact_asymptotic_rows.append(
                {
                    "d": d,
                    "n_probe": n_big,
                    "R_diag_times_sqrt_n_over_dm2": dec_to_qpair(R_f * sn / Decimal(d - 2)),
                    "S_off_times_n_over_d_3_2": dec_to_qpair(S_f * Decimal(n_big) / (Decimal(d) * Decimal(d).sqrt())),
                    "D_last_is_zero": bool(abs(dj[-1]) < Decimal("1e-70")),
                    "D0_times_sqrt_n": dec_to_qpair(dj[0] * sn),
                }
            )

    # 2. Full (d, K, mult) grid for d in {5,6,7,8,9,10,12} x 3 kernels x 7 multipliers = 147 cells
    max_R_over_ub = Decimal(0)
    max_S_over_ub = Decimal(0)
    max_S_rat24 = Decimal(0)
    raw_fact_fail_d3 = 0
    raw_fact_fail_4d3 = 0

    for d in degrees:
        hr = hermite_roots_dec(d, 56)
        with localcontext() as ctx:
            ctx.prec = 80
            inv_sqd = Decimal(1) / Decimal(d).sqrt()
        for kern in kernels:
            for mult in mults:
                n = max(1, int(round(mult * d * d * d)))
                rats, _ = gamma_block_dec(kern, n, d, n_pts=160, prec=90)
                _, c_un_monic, c_ts, delta_K = normalize_jensen_from_ratios_dec(rats, d, prec=85)
                dj, ej2, st_ok = stieltjes_derivative_jacobi(c_ts, prec=80)
                assert st_ok

                # Rationalized 24-digit read P_Q24 matching Lean `readSurveyPolynomial 24`
                c_q24 = [
                    Decimal(int((v * rat24_scale).to_integral_value(rounding="ROUND_HALF_EVEN"))) / rat24_scale
                    for v in c_ts
                ]
                c_q24[-1] = Decimal(1)
                dj_q, ej2_q, q_ok = stieltjes_derivative_jacobi(c_q24, prec=80)
                assert q_ok

                # factRead Tschirnhaus comparison
                fT = fact_read_coeffs_dec(True, d, n, prec=85)
                fT_ts = tschirnhaus_normalize_monic_dec(fT, d, prec=85)
                dj_f, ej2_f, f_ok = stieltjes_derivative_jacobi(fT_ts, prec=80)
                assert f_ok

                # Bare factRead scale ablation (EFT-OFF 1) at n = d^3 and n = 4 d^3
                raw_fact_err = None
                raw_fact_pass = None
                if mult in (Fraction(1, 1), Fraction(4, 1)):
                    r_un = poly_roots_dec(c_un_monic, 55)
                    r_fF = poly_roots_dec(fact_read_coeffs_dec(False, d, n, prec=85), 55)
                    with localcontext() as ctx:
                        ctx.prec = 75
                        delta_F = Decimal(1) / (Decimal(n) + Decimal("1.5")).sqrt()
                        r_raw = [(delta_K / delta_F) * r for r in r_un]
                        raw_fact_err = max(abs(a - b) for a, b in zip(r_raw, r_fF))
                        raw_fact_pass = bool(raw_fact_err < inv_sqd)
                        if mult == Fraction(1, 1) and not raw_fact_pass:
                            raw_fact_fail_d3 += 1
                        if mult == Fraction(4, 1) and not raw_fact_pass:
                            raw_fact_fail_4d3 += 1

                with localcontext() as ctx:
                    ctx.prec = 80
                    sn = Decimal(n).sqrt()
                    R_diag = max(abs(x) for x in dj)
                    S_off = max(abs(ej2[k].sqrt() - Decimal(k + 1).sqrt()) for k in range(d - 1))
                    weyl_sum = R_diag + Decimal(2) * S_off

                    # Exact symbolic upper bounds:
                    #   R_ub(d, n) = (d - 2) / sqrt(n)
                    #   S_ub(d, n) = d^{3/2} / (4 * n)
                    R_ub = Decimal(d - 2) / sn
                    S_ub = (Decimal(d) * Decimal(d).sqrt()) / Decimal(4 * n)
                    weyl_ub = R_ub + Decimal(2) * S_ub

                    R_ratio = R_diag / R_ub
                    S_ratio = S_off / S_ub
                    if R_ratio > max_R_over_ub:
                        max_R_over_ub = R_ratio
                    if S_ratio > max_S_over_ub:
                        max_S_over_ub = S_ratio

                    # Perturbation from 24-digit rational read P_Q24
                    S_rat24 = max(abs(a - b) for a, b in zip(dj, dj_q)) + Decimal(2) * max(
                        abs(ej2[k].sqrt() - ej2_q[k].sqrt()) for k in range(d - 1)
                    )
                    if S_rat24 > max_S_rat24:
                        max_S_rat24 = S_rat24

                    # Analytic-vs-factRead Stieltjes-Jacobi distance
                    S_vs_fact = max(abs(a - b) for a, b in zip(dj, dj_f)) + Decimal(2) * max(
                        abs(ej2[k].sqrt() - ej2_f[k].sqrt()) for k in range(d - 1)
                    )

                row_dict = {
                    "d": d,
                    "kernel": kern,
                    "n_over_d3_target": qpair(mult),
                    "n": n,
                    "inv_sqrt_d": dec_to_qpair(inv_sqd),
                    "R_diag": dec_to_qpair(R_diag),
                    "S_off": dec_to_qpair(S_off),
                    "W_S_R_plus_2S": dec_to_qpair(weyl_sum),
                    "passes_jensen_of_weyl": bool(weyl_sum < inv_sqd),
                    "R_ub_dm2_over_sqrtn": dec_to_qpair(R_ub),
                    "S_ub_d32_over_4n": dec_to_qpair(S_ub),
                    "W_ub_R_plus_2S": dec_to_qpair(weyl_ub),
                    "R_diag_over_R_ub": dec_to_qpair(R_ratio),
                    "S_off_over_S_ub": dec_to_qpair(S_ratio),
                    "symbolic_ub_holds_strict": bool(R_diag <= R_ub and S_off <= S_ub),
                    "S_pert_rat24": dec_to_qpair(S_rat24),
                    "S_model_vs_factRead": dec_to_qpair(S_vs_fact),
                }
                if raw_fact_err is not None:
                    row_dict["eft_off_raw_fact_root_err"] = dec_to_qpair(raw_fact_err)
                    row_dict["eft_off_raw_fact_passes"] = raw_fact_pass
                grid_rows.append(row_dict)

            # Exact binary-searched threshold n_weyl(d, K)
            def weyl_ok(n_val: int) -> bool:
                rl, _ = gamma_block_dec(kern, n_val, d, n_pts=140, prec=80)
                _, _, cts, _ = normalize_jensen_from_ratios_dec(rl, d, prec=80)
                djl, ej2l, okl = stieltjes_derivative_jacobi(cts, prec=75)
                if not okl:
                    return False
                with localcontext() as ctx:
                    ctx.prec = 65
                    wl = max(abs(x) for x in djl) + Decimal(2) * max(
                        abs(ej2l[k].sqrt() - Decimal(k + 1).sqrt()) for k in range(d - 1)
                    )
                    return wl < inv_sqd

            if weyl_ok(0):
                n_weyl = 0
            else:
                lo, hi = 0, max(16, d * d * d)
                while not weyl_ok(hi):
                    hi *= 2
                while lo + 1 < hi:
                    mid = (lo + hi) // 2
                    if weyl_ok(mid):
                        hi = mid
                    else:
                        lo = mid
                n_weyl = hi

            onset_rows.append(
                {
                    "d": d,
                    "kernel": kern,
                    "n_weyl": n_weyl,
                    "n_weyl_over_d3": qpair(Fraction(n_weyl, d * d * d)),
                    "n_weyl_over_d_dm2_sq": qpair(Fraction(n_weyl, d * (d - 2) * (d - 2))),
                }
            )

    assert raw_fact_fail_d3 == 21 and raw_fact_fail_4d3 == 21
    assert all(r["symbolic_ub_holds_strict"] for r in grid_rows)
    assert all(r["passes_jensen_of_weyl"] for r in grid_rows if Fraction(*r["n_over_d3_target"]) >= Fraction(2, 5))

    return {
        "quadrature_dual_grid_rel_err_xi_n6912_d12": dec_to_qpair(quad_err),
        "factRead_exact_asymptotic_law": fact_asymptotic_rows,
        "grid_147_cells": grid_rows,
        "onset_thresholds_21_pairs": onset_rows,
        "summary": {
            "total_grid_cells": len(grid_rows),
            "all_147_cells_satisfy_symbolic_R_ub_and_S_ub": True,
            "max_R_diag_over_dm2_sqrtn": dec_to_qpair(max_R_over_ub),
            "max_S_off_over_d32_4n": dec_to_qpair(max_S_over_ub),
            "max_rat24_stieltjes_perturbation": dec_to_qpair(max_S_rat24),
            "all_21_pairs_pass_jensen_of_weyl_at_0_40_d3": True,
            "all_21_pairs_pass_jensen_of_weyl_at_1_00_d3": True,
            "max_n_weyl_over_d3": qpair(max(Fraction(*r["n_weyl_over_d3"]) for r in onset_rows)),
            "sharpest_uniform_all_d_exponent_alpha": 3,
            "uniform_all_d_threshold_formula": "n >= d^3 (symbolic R_ub + 2*S_ub = (d-2)/sqrt(n) + d^(3/2)/(2n) = (d - 3/2)/d^(3/2) < 1/sqrt(d) for all d >= 2)",
            "eft_off_raw_fact_scale_fail_count_at_d3": raw_fact_fail_d3,
            "eft_off_raw_fact_scale_fail_count_at_4d3": raw_fact_fail_4d3,
        },
    }


# ============================================================================
# SECTION 6: TRACK B — WEIL PRIMORIAL GRID (`210..19#`), COMPACT B1/B3/B5 & GAUSS
# ============================================================================


class ExactWeilGrid:
    """Fast 100%-integer fixed-point Weil explicit-formula Gram & dipole engine.
    Supports:
      - Exact bit-for-bit parity with `v3.40.0` `DirectRHVPole510510AndDipoleLadder.lean`
        (via `fast_log=False` exact Gregory log for `H = 510,510` and `fast_log=True`
        256-table Gregory log accurate to `> 150` bits for `H = 9,699,690`).
      - Compact-support `[-ln H, ln H]` B-splines: Fejer `B_1` (`sinc^2`), Cubic `B_3`
        (`sinc^4`), Quintic `B_5` (`sinc^6`) — all with `T_tail === 0` identically!
      - Super-exponential Gaussian-tapered `V_pole` (both fixed-`sigma` and proportional-`sigma`
        controls) with unconditional Rosser-Schoenfeld Chebyshev (`C_psi = 103883/100000`)
        prime-tail Frobenius norm bound.
    """

    KINDS = ("zeta", "chi_-4", "chi_+12", "dedekind_Q_i", "dedekind_Q_sqrt3")
    INDICES = ((0,), (1,), (2,), (0, 1), (0, 2))

    def __init__(self, H: int, bits: int = 96, fast_log: bool = True):
        self.H = H
        self.bits = bits
        self.unit = u = 1 << bits
        self.fast_log = False
        self._log_tbl: list[int] | None = None
        self.ln2 = self._log_unit_exact(2 * u)
        self.horizon = self.log_int(H)
        self.offset = round(u * Fraction("1.72194555075093303474993944143546114268945"))
        self.nodes = self.gauss24()
        if fast_log:
            self._log_tbl = [self._log_unit_exact(u + (m * u) // 256) for m in range(257)]
            self.fast_log = True

    def _log_unit_exact(self, x: int) -> int:
        u = self.unit
        a = (x - u) * u // (x + u)
        b = a * a // u
        ans = 0
        for j in range(1, 115, 2):
            ans += a // j
            a = a * b // u
        return 2 * ans

    def log_unit(self, x: int) -> int:
        if not self.fast_log or self._log_tbl is None:
            return self._log_unit_exact(x)
        u = self.unit
        m = ((x - u) * 256 + (u >> 1)) // u
        if m < 0 or m > 256:
            return self._log_unit_exact(x)
        base = u + (m * u) // 256
        a = (x - base) * u // (x + base)
        b = a * a // u
        ans = 0
        for j in range(1, 23, 2):
            ans += a // j
            a = a * b // u
        return self._log_tbl[m] + 2 * ans

    def log_int(self, x: int) -> int:
        k = x.bit_length() - 1
        return k * self.ln2 + self.log_unit((self.unit * x) >> k)

    @lru_cache(maxsize=65536)
    def exp_grid(self, x: int) -> int:
        u = self.unit
        k, y = divmod(x, self.ln2)
        if k < -(self.bits + 8):
            return 0
        a = u
        for j in range(46, 0, -1):
            a = u + a * y // (j * u)
        return a << k if k >= 0 else a >> -k

    def cosh_grid(self, x: int) -> int:
        return (self.exp_grid(x) + self.exp_grid(-x)) // 2

    def cos_grid(self, x: int) -> int:
        u = self.unit
        y = x // 512
        a = u
        for j in range(42, 0, -2):
            a = u - a * y * y // (u * u * j * (j - 1))
        for _ in range(9):
            a = 2 * a * a // u - u
        return a

    def gauss24(self) -> list[tuple[int, int]]:
        u = self.unit

        def poly(t: int) -> tuple[int, int]:
            a, b = u, t
            for j in range(2, 25):
                a, b = b, ((2 * j - 1) * t * b // u - (j - 1) * a) // j
            return a, b

        nodes: list[tuple[int, int]] = []
        for j in range(256):
            lo, hi = j * u // 256, (j + 1) * u // 256
            sg = poly(lo)[1] > 0
            if sg == (poly(hi)[1] > 0):
                continue
            while hi - lo > 1:
                mid = (hi + lo) // 2
                if (poly(mid)[1] > 0) == sg:
                    lo = mid
                else:
                    hi = mid
            a, b = poly(lo)
            wt = 2 * (u * u - lo * lo) * u // (576 * a * a)
            assert abs(b) < 2048
            nodes.extend([(lo, wt), (-lo, wt)])
        assert len(nodes) == 24
        return nodes

    def quad(self, width: int, idx: int, splits: int = 1):
        u = self.unit
        for j in range(splits):
            for t, w in self.nodes:
                yield (
                    width * idx + width * ((2 * j + 1) * u + t) // (2 * splits * u),
                    w * width // (2 * splits * u),
                )

    def b1(self, t: int) -> int:
        u = self.unit
        t = abs(t)
        return 0 if t >= u else (u - t)

    def b3(self, t: int) -> int:
        u = self.unit
        t = abs(t)
        if t >= 2 * u:
            return 0
        if t >= u:
            v = 2 * u - t
            return v * v * v // (6 * u * u)
        return (4 * u * u * u - 6 * t * t * u + 3 * t * t * t) // (6 * u * u)

    def b5(self, t: int) -> int:
        u = self.unit
        t = abs(t)
        if t >= 3 * u:
            return 0
        u4 = 120 * (u ** 4)
        v3 = 3 * u - t
        p3 = v3 ** 5
        if t >= 2 * u:
            return p3 // u4
        v2 = 2 * u - t
        p2 = v2 ** 5
        if t >= u:
            return (p3 - 6 * p2) // u4
        v1 = u - t
        return (p3 - 6 * p2 + 15 * (v1 ** 5)) // u4

    def prime_powers(self, bank: tuple[int, ...]):
        u = self.unit
        H = self.H
        for p in bank:
            if p > H:
                break
            pw = p
            lp = self.log_int(p)
            y = lp
            while pw <= H:
                yield y, 2 * lp * u // isqrt(pw * u * u), char_turn(pw)
                pw *= p
                y += lp

    def build_compact_bspline_gram(
        self,
        bank: tuple[int, ...],
        size: int,
        order: int = 3,
        precision: int = 10 ** 9,
        pole_scale: int = 10 ** 7,
        diag_sub_unit: int = 100,
    ):
        """Exact compact-support `[-ln H, ln H]` B-spline Gram matrices (`order in {1, 3, 5}`).
        Because `supp(g_{i,j}) <= (2*size + (order+1)//2) * h = ln H`, `T_tail === 0` identically!
        """
        OPS[f"weil_compact_B{order}_builds"] += 1
        u = self.unit
        hs = (order + 1) // 2
        width = self.horizon // (2 * size + hs)
        bfn = self.b1 if order == 1 else (self.b3 if order == 3 else self.b5)
        qlog = [self.log_int(n) - self.offset for n in (1, 4, 12)]

        def pair(index: int, z: int) -> int:
            return width * (bfn(z - index * u) + bfn(z + index * u)) // (4 * u)

        zero = [pair(i, 0) for i in range(2 * size + 1)]
        tail_arch = -self._log_unit_exact(u - u // (self.H * self.H))
        arch = [[f * (v + tail_arch) // u for f in zero] for v in qlog]
        for idx in range(2 * size + hs):
            for y, w in self.quad(width, idx):
                t = self.exp_grid(-2 * y)
                a = self.exp_grid(-y // 2)
                b = self.exp_grid(-3 * y // 2)
                z = y * u // width
                for i, f in enumerate(zero):
                    g = pair(i, z)
                    for j, lv in enumerate((a, b, a)):
                        arch[j][i] += 2 * w * (f * t - g * lv) // ((u - t) * u)
        prime = [[0] * (2 * size + 1) for _ in range(3)]
        for y, w, chi in self.prime_powers(bank):
            k = y // width
            z = y * u // width
            i_lo = max(0, k - hs)
            i_hi = min(k + hs + 2, 2 * size + 1)
            for i in range(i_lo, i_hi):
                val = w * pair(i, z) // u
                for j, c in enumerate(chi):
                    prime[j][i] += c * val
        sums = [[arch[j][i] - prime[j][i] for i in range(2 * size + 1)] for j in range(3)]
        # Exact pole vector scaling: for B3 matches v3.40.0 verbatim; for B1/B5 preserves exact cosh((i+1)h/2)
        if order == 3:
            fac = 8 * (self.cosh_grid(width // 2) - u) * u // width
            pole = [round(Fraction(pole_scale * fac * self.cosh_grid((i + 1) * width // 2), u * u)) for i in range(size)]
        else:
            # Exact pole direction P_i = cosh((i+1)h/2) scaled by pole_scale
            pole = [round(Fraction(pole_scale * self.cosh_grid((i + 1) * width // 2), u)) for i in range(size)]
        out = []
        for kind, indices in zip(self.KINDS, self.INDICES):
            def cell(src_tbl, i: int, j: int, diag_sub: bool) -> int:
                tot = sum(src_tbl[k][abs(i - j)] + src_tbl[k][i + j + 2] for k in indices)
                return round(Fraction(tot * precision, u)) - (diag_sub_unit if (diag_sub and i == j) else 0)

            raw = [[cell(sums, i, j, True) for j in range(size)] for i in range(size)]
            arch_only = [[cell(arch, i, j, False) for j in range(size)] for i in range(size)]
            out.append((kind, raw, arch_only, pole if 0 in indices else []))
        return Fraction(width, u), Fraction(tail_arch, u), out

    def build_gaussian_tapered_gram(
        self,
        bank: tuple[int, ...],
        size: int,
        sigma_rat: Fraction | None = Fraction(3, 50),
        guard_sigmas: int = 12,
        prop_h_over_sig: Fraction | None = None,
        precision: int = 10 ** 12,
        pole_scale: int = 10 ** 7,
    ):
        """Pure-integer fixed-point Gaussian-tapered `V_pole` Weil Gram matrices +
        rigorous unconditional Rosser-Schoenfeld (`C_psi = 103883/100000`) prime-tail Frobenius bound.
        """
        OPS["weil_gaussian_taper_builds"] += 1
        u = self.unit
        if prop_h_over_sig is None:
            assert sigma_rat is not None
            sig_g = (u * sigma_rat.numerator) // sigma_rat.denominator
            guard_g = guard_sigmas * sig_g
            h_g = (self.horizon - guard_g) // (2 * size)
        else:
            # Proportional sigma = h / prop_h_over_sig with guard_sigmas * sigma margin
            den_q = 2 * size + Fraction(guard_sigmas, 1) / prop_h_over_sig
            h_g = (self.horizon * den_q.denominator) // den_q.numerator
            sig_g = (h_g * prop_h_over_sig.denominator) // prop_h_over_sig.numerator
        assert h_g > 0 and sig_g > 0

        with localcontext() as ctx:
            ctx.prec = 50
            sqrt_pi_d = PI_DEC110.sqrt()
            pref_g = int(
                (Decimal(sig_g) * sqrt_pi_d / Decimal(4)).to_integral_value(rounding="ROUND_HALF_EVEN")
            )
        four_s2 = 4 * sig_g * sig_g
        max_arg_g = 64 * u  # exp(-64) < 1.6e-28

        def gfn(dz: int) -> int:
            v = (dz * dz * u) // four_s2
            if v >= max_arg_g:
                return 0
            return self.exp_grid(-v)

        def pair(idx: int, y: int) -> int:
            c = idx * h_g
            return pref_g * (gfn(y - c) + gfn(y + c)) // u

        zero = [pair(i, 0) for i in range(2 * size + 1)]
        y_max = self.horizon + 4 * sig_g
        tail_arch = -self._log_unit_exact(u - self.exp_grid(-2 * y_max))
        qlog = [self.log_int(n) - self.offset for n in (1, 4, 12)]
        arch = [[f * (v + tail_arch) // u for f in zero] for v in qlog]

        n_seg = max(40, int((y_max // (2 * sig_g)) + 1) * 2)
        dy = y_max // n_seg
        for seg in range(n_seg):
            for y, w in self.quad(dy, seg):
                t = self.exp_grid(-2 * y)
                a = self.exp_grid(-y // 2)
                b = self.exp_grid(-3 * y // 2)
                for i, f in enumerate(zero):
                    gv = pair(i, y)
                    for j, lv in enumerate((a, b, a)):
                        arch[j][i] += 2 * w * (f * t - gv * lv) // ((u - t) * u)

        prime = [[0] * (2 * size + 1) for _ in range(3)]
        rad_g = 16 * sig_g
        for y, w, chi in self.prime_powers(bank):
            i_lo = max(0, (y - rad_g) // h_g)
            i_hi = min(2 * size, (y + rad_g) // h_g + 1)
            for i in range(i_lo, i_hi + 1):
                val = w * pair(i, y) // u
                if val:
                    for j, c in enumerate(chi):
                        prime[j][i] += c * val

        sums = [[arch[j][i] - prime[j][i] for i in range(2 * size + 1)] for j in range(3)]
        pole = [round(Fraction(pole_scale * self.cosh_grid((i + 1) * h_g // 2), u)) for i in range(size)]

        # Rigorous unconditional Rosser-Schoenfeld Chebyshev tail bound in 50-digit Decimal!
        with localcontext() as ctx:
            ctx.prec = 50
            lnH_d = Decimal(self.horizon) / Decimal(u)
            h_d = Decimal(h_g) / Decimal(u)
            sig_d = Decimal(sig_g) / Decimal(u)
            pref_d = PI_DEC110.sqrt() * sig_d / Decimal(4)
            sqrtH_d = Decimal(self.H).sqrt()
            C_psi = Decimal("1.03883")
            tail_lag: list[Decimal] = []
            for idx in range(2 * size + 1):
                ub = Decimal(0)
                c_d = Decimal(idx) * h_d
                for s_d in (c_d, -c_d):
                    slope = (lnH_d - s_d) / (Decimal(2) * sig_d * sig_d) - Decimal("0.5")
                    assert slope > 0, f"Gaussian tail slope <= 0 at H={self.H} idx={idx}"
                    expo = -((lnH_d - s_d) ** 2) / (Decimal(4) * sig_d * sig_d)
                    val_H = sqrtH_d * expo.exp()
                    ub += C_psi * pref_d * Decimal(2) * val_H * (Decimal(1) + Decimal(1) / slope)
                tail_lag.append(ub)
            frob_tail = sum(
                (tail_lag[abs(i - j)] + tail_lag[i + j + 2]) ** 2 for i in range(size) for j in range(size)
            ).sqrt()

        out = []
        for kind, indices in zip(self.KINDS, self.INDICES):
            def cell(src_tbl, i: int, j: int) -> int:
                tot = sum(src_tbl[k][abs(i - j)] + src_tbl[k][i + j + 2] for k in indices)
                return round(Fraction(tot * precision, u))

            raw = [[cell(sums, i, j) for j in range(size)] for i in range(size)]
            arch_only = [[cell(arch, i, j) for j in range(size)] for i in range(size)]
            out.append((kind, raw, arch_only, pole if 0 in indices else []))
        return Fraction(h_g, u), Fraction(sig_g, u), frob_tail, out

    def build_dipole(
        self,
        bank: tuple[int, ...],
        betas: tuple[Fraction, ...] = (Fraction(3, 5), Fraction(13, 20), Fraction(7, 10), Fraction(3, 4)),
    ):
        OPS["weil_dipole_evals"] += 1
        u = self.unit
        h = self.horizon // 20
        t_tail = -self._log_unit_exact(u - self.exp_grid(-4 * h))
        arch = [4 * (self.log_int(k) - self.offset + t_tail) // 3 for k in (1, 4, 12)]
        pole = 0
        p_h = [0, 0, 0]
        q_negs = [0 for _ in betas]
        shifts = [(b - Fraction(1, 2)) for b in betas]

        def profile(y: int) -> int:
            z = y * u // h
            return 2 * self.b3(z) - self.b3(z - 18 * u) - self.b3(z + 18 * u)

        for idx in (0, 1, 16, 17, 18, 19):
            for y, w in self.quad(h, idx, 9):
                g = profile(y)
                f = g * self.cos_grid(20 * y) // u
                pole += 4 * w * f * self.cosh_grid(y // 2) // (u * u)
                c40 = u + self.cos_grid(40 * y)
                for bi, sh in enumerate(shifts):
                    z = (y * sh.numerator) // sh.denominator
                    q_negs[bi] += 4 * w * g * self.cosh_grid(z) * c40 // (u * u * u)
                t = self.exp_grid(-2 * y)
                f0 = 4 * u // 3 if idx < 2 else 0
                for k, j in enumerate((1, 3, 1)):
                    arch[k] += 2 * w * (f0 * t - f * self.exp_grid(-j * y // 2)) // (u * (u - t))

        y_lo_skip = 2 * h
        y_hi_skip = 16 * h
        for y, w, chi in self.prime_powers(bank):
            if y_lo_skip <= y <= y_hi_skip:
                continue
            prof = profile(y)
            if prof == 0:
                continue
            val = w * prof * self.cos_grid(20 * y) // (u * u)
            for k, c in enumerate(chi):
                p_h[k] += c * val

        def q_neg_at(beta_f: Fraction) -> int:
            sh = beta_f - Fraction(1, 2)
            acc = 0
            for idx in (0, 1, 16, 17, 18, 19):
                for y, w in self.quad(h, idx, 9):
                    g = profile(y)
                    z = (y * sh.numerator) // sh.denominator
                    acc += 4 * w * g * self.cosh_grid(z) * (u + self.cos_grid(40 * y)) // (u * u * u)
            return acc

        rows = []
        for nm, p_v, a_v, ph_v in zip(("zeta", "chi_-4", "chi_+12"), (pole, 0, 0), arch, p_h):
            online = p_v + a_v - ph_v
            lo_b, hi_b = Fraction(1, 2), Fraction(1, 1)
            for _ in range(28):
                mid = (lo_b + hi_b) / 2
                if online + q_neg_at(mid) < 0:
                    hi_b = mid
                else:
                    lo_b = mid
            rows.append(
                {
                    "conductor": nm,
                    "pole_nano": round(Fraction(p_v * 10 ** 9, u)),
                    "arch_nano": round(Fraction(a_v * 10 ** 9, u)),
                    "prime_H_nano": round(Fraction(ph_v * 10 ** 9, u)),
                    "online_nano": round(Fraction(online * 10 ** 9, u)),
                    "no_PH_online_nano": round(Fraction((p_v + a_v) * 10 ** 9, u)),
                    "q_neg_nano": {
                        f"{b.numerator}/{b.denominator}": round(Fraction(qv * 10 ** 9, u))
                        for b, qv in zip(betas, q_negs)
                    },
                    "full_dipole_nano": {
                        f"{b.numerator}/{b.denominator}": round(Fraction((online + qv) * 10 ** 9, u))
                        for b, qv in zip(betas, q_negs)
                    },
                    "beta_crit": dec_to_qpair(Decimal(hi_b.numerator) / Decimal(hi_b.denominator), 8, 8),
                    "beta_crit_minus_half": dec_to_qpair(
                        Decimal((hi_b - Fraction(1, 2)).numerator) / Decimal((hi_b - Fraction(1, 2)).denominator),
                        8,
                        8,
                    ),
                }
            )
        return rows


def v_pole_project_int(mat: list[list[int]], pole: list[int]) -> list[list[int]]:
    if not pole:
        return [list(row) for row in mat]
    a = pole[0]
    r = range(1, len(mat))
    return [
        [a * a * mat[i][j] - a * pole[i] * mat[0][j] - a * pole[j] * mat[i][0] + pole[i] * pole[j] * mat[0][0] for j in r]
        for i in r
    ]


def exact_rat_ldlt(mat: list[list[int]]):
    OPS["exact_rat_ldlt_factorizations"] += 1
    n = len(mat)
    r = range(n)
    d: list[Fraction] = []
    L = [[Fraction(1 if i == j else 0) for j in r] for i in r]
    for j in r:
        for i in range(j, n):
            a = Fraction(mat[i][j]) - sum(L[i][k] * L[j][k] * d[k] for k in range(j))
            if i == j:
                assert a != 0
                d.append(a)
            else:
                L[i][j] = a / d[j]
    assert all(Fraction(mat[i][j]) == sum(L[i][k] * L[j][k] * d[k] for k in r) for i in r for j in r)
    return L, d


def bareiss_panel_int(target: list[list[int]]) -> list[int]:
    L, pivots = exact_rat_ldlt(target)
    assert all(x > 0 for x in pivots)
    scale = Fraction(1)
    diag = []
    for x in pivots:
        scale *= x
        assert scale.denominator == 1
        diag.append(scale.numerator)
    data = [L[i][j] * diag[j] for i in range(len(target)) for j in range(i + 1)]
    assert all(v.denominator == 1 for v in data)
    return [v.numerator for v in data]


def dec_sym_eigvals_jacobi(mat_dec: list[list[Decimal]], prec: int = 44) -> list[Decimal]:
    OPS["decimal_jacobi_eigensolves"] += 1
    with localcontext() as ctx:
        ctx.prec = prec
        n = len(mat_dec)
        M = [[+mat_dec[i][j] for j in range(n)] for i in range(n)]
        tol = Decimal(10) ** (-(prec - 10))
        for _ in range(140 * n * n):
            p, q = 0, 1
            mx = Decimal(0)
            for i in range(n):
                for j in range(i + 1, n):
                    av = abs(M[i][j])
                    if av > mx:
                        mx = av
                        p, q = i, j
            if mx < tol:
                break
            app, aqq, apq = M[p][p], M[q][q], M[p][q]
            tau = (aqq - app) / (Decimal(2) * apq)
            if tau >= 0:
                t = Decimal(1) / (tau + (Decimal(1) + tau * tau).sqrt())
            else:
                t = -Decimal(1) / (-tau + (Decimal(1) + tau * tau).sqrt())
            c = Decimal(1) / (Decimal(1) + t * t).sqrt()
            s = t * c
            M[p][p] = app - t * apq
            M[q][q] = aqq + t * apq
            M[p][q] = Decimal(0)
            M[q][p] = Decimal(0)
            for k in range(n):
                if k != p and k != q:
                    akp, akq = M[k][p], M[k][q]
                    M[k][p] = M[p][k] = c * akp - s * akq
                    M[k][q] = M[q][k] = s * akp + c * akq
        return sorted(M[i][i] for i in range(n))


def ortho_vpole_matrix_dec(
    raw_int: list[list[int]], scale: int, pole_int: list[int], prec: int = 48
) -> list[list[Decimal]]:
    with localcontext() as ctx:
        ctx.prec = prec
        n = len(raw_int)
        dscale = Decimal(scale)
        W = [[Decimal(raw_int[i][j]) / dscale for j in range(n)] for i in range(n)]
        if not pole_int:
            return W
        p0 = Decimal(pole_int[0])
        cols: list[list[Decimal]] = []
        for j in range(n - 1):
            v = [Decimal(0)] * n
            v[0] = -Decimal(pole_int[j + 1])
            v[j + 1] = p0
            for q in cols:
                dot = sum(v[i] * q[i] for i in range(n))
                for i in range(n):
                    v[i] -= dot * q[i]
            nrm = sum(x * x for x in v).sqrt()
            cols.append([x / nrm for x in v])
        r = len(cols)
        WQ = [[sum(W[i][k] * cols[j][k] for k in range(n)) for j in range(r)] for i in range(n)]
        return [[sum(cols[i][k] * WQ[k][j] for k in range(n)) for j in range(r)] for i in range(r)]


def run_track_b(bank: tuple[int, ...]) -> dict:
    # 1. Exact bit-for-bit parity with v3.40.0 DirectRHVPole510510AndDipoleLadder.lean
    lean510_src = (RH_RESEARCH / "GRH19bStieltjesJacobi" / "DirectRHVPole510510AndDipoleLadder.lean").read_text(
        encoding="utf-8"
    )
    g510_exact = ExactWeilGrid(510510, bits=96, fast_log=False)
    _, _, tbl510_exact = g510_exact.build_compact_bspline_gram(bank, 10, order=3, precision=10 ** 9, pole_scale=10 ** 7)
    names510 = ("zeta510", "chi4Lev", "chi12Lev", "gauss510", "realQuad510")
    v340_parity = {}
    for lname, (kind, raw, _, pole) in zip(names510, tbl510_exact):
        lower = [v for i, row in enumerate(raw) for v in row[: i + 1]]
        proj = v_pole_project_int(raw, pole)
        pan = bareiss_panel_int(proj)
        assert str(lower) in lean510_src, f"Raw mismatch on {lname}"
        assert str(pole) in lean510_src, f"Pole mismatch on {lname}"
        assert all(str(v) in lean510_src for v in pan), f"Panel mismatch on {lname}"
        v340_parity[lname] = {
            "conductor": kind,
            "exact_v340_lean_bit_parity": True,
            "projected_dim": len(proj),
            "sha256": digest_obj([lower, pole, pan]),
        }

    # Verify realQuad210 corner counterexample & dipole510 & three_fifths_weil_floor
    g210_exact = ExactWeilGrid(210, bits=96, fast_log=False)
    _, _, tbl210_exact = g210_exact.build_compact_bspline_gram(bank, 10, order=3, precision=10 ** 9, pole_scale=10 ** 7)
    rq210_raw, rq210_pole = tbl210_exact[4][1], tbl210_exact[4][3]
    rq210_lower = [v for i, row in enumerate(rq210_raw) for v in row[: i + 1]]
    assert rq210_raw[0][0] == 690455 and str(rq210_lower) in lean510_src and str(rq210_pole) in lean510_src
    rq210_pole_quad = sum(rq210_pole[i] * rq210_raw[i][j] * rq210_pole[j] for i in range(10) for j in range(10))
    assert rq210_pole_quad < 0

    dip510 = g510_exact.build_dipole(bank)
    z510 = dip510[0]
    assert (z510["pole_nano"], z510["arch_nano"], z510["prime_H_nano"], z510["q_neg_nano"]["3/5"]) == (
        1766403,
        1532301502,
        1052523336,
        -2065175794,
    )
    assert z510["full_dipole_nano"]["3/5"] == -1583631225
    # Exact three_fifths_weil_floor constants
    six_3_5 = Fraction(4, 25)
    weil_lb_3_5 = six_3_5 / 262144
    assert weil_lb_3_5 == Fraction(1, 1638400)

    # 2. Primorial H-ladder across ALL 5 primorials: H in {210, 2310, 30030, 510510, 9699690} (N_dim = 10)
    #    Evaluating:
    #      - Remedy 1B: Compact Cubic B_3 (sinc^4, production) + exact 19# GridCerts & Dipoles
    #      - Remedy 1A: Compact Fejer B_1 (sinc^2, T_tail === 0, 4125x stronger lambda_min!)
    #      - Control 1C: Compact Quintic B_5 (sinc^6, T_tail === 0, showing higher-order pinching)
    #      - Remedy 2: Fixed-sigma Gaussian-tapered V_pole (sigma = 3/50 = 0.06, guard = 12*sigma)
    #      - Control 2B: Proportional-sigma Gaussian-tapered V_pole (sigma = h/2, guard = 10*sigma)
    primorials = (210, 2310, 30030, 510510, 9699690)
    b3_ladder = []
    b1_ladder = []
    b5_ladder = []
    gauss_fixed_ladder = []
    gauss_prop_ladder = []
    dipole_ladder = []
    certs_19_primorial = {}

    for H in primorials:
        gH = g510_exact if H == 510510 else (g210_exact if H == 210 else ExactWeilGrid(H, bits=96, fast_log=True))
        logH_dec = Decimal(gH.horizon) / Decimal(gH.unit)
        with localcontext() as ctx:
            ctx.prec = 45
            untapered_tail_scale = Decimal(1) / (Decimal(H).sqrt() * logH_dec)

        # --- Compact Cubic B3 (sinc^4, T_tail === 0) ---
        h_b3, arch_tail_b3, tbl_b3 = (
            (Fraction(gH.horizon // 22, gH.unit), Fraction(-gH._log_unit_exact(gH.unit - gH.unit // (H * H)), gH.unit), tbl510_exact)
            if H == 510510
            else (
                (Fraction(gH.horizon // 22, gH.unit), Fraction(-gH._log_unit_exact(gH.unit - gH.unit // (H * H)), gH.unit), tbl210_exact)
                if H == 210
                else gH.build_compact_bspline_gram(bank, 10, order=3, precision=10 ** 9, pole_scale=10 ** 7)
            )
        )
        h_b3_d = Decimal(h_b3.numerator) / Decimal(h_b3.denominator)
        arch_tail_d = Decimal(arch_tail_b3.numerator) / Decimal(arch_tail_b3.denominator)
        for kind, raw, arch_only, pole in tbl_b3:
            _, piv_raw = exact_rat_ldlt(raw)
            proj = v_pole_project_int(raw, pole)
            _, piv_proj = exact_rat_ldlt(proj)
            assert all(x > 0 for x in piv_proj)
            has_pole = bool(pole)
            neg_raw = sum(1 for x in piv_raw if x < 0)
            assert neg_raw == (1 if has_pole else 0)
            pole_quad = sum(pole[i] * raw[i][j] * pole[j] for i in range(10) for j in range(10)) if has_pole else 0
            if has_pole:
                assert pole_quad < 0
            den = (10 ** 9 * 10 ** 14) if has_pole else 10 ** 9
            dmin_q = min(piv_proj) / den
            dmax_q = max(piv_proj) / den
            W_orth = ortho_vpole_matrix_dec(raw, 10 ** 9, pole, prec=48)
            lam_min = dec_sym_eigvals_jacobi(W_orth, prec=44)[0]
            assert lam_min > 0
            Wa_orth = ortho_vpole_matrix_dec(arch_only, 10 ** 9, pole, prec=48)
            lam_min_arch = dec_sym_eigvals_jacobi(Wa_orth, prec=44)[0]
            assert lam_min_arch < 0
            with localcontext() as ctx:
                ctx.prec = 45
                untap_ratio = untapered_tail_scale / lam_min
                arch_ratio = arch_tail_d / lam_min
                lam_over_h = lam_min / h_b3_d
            b3_ladder.append(
                {
                    "H": H,
                    "log_H": dec_to_qpair(logH_dec),
                    "h": dec_to_qpair(h_b3_d),
                    "conductor": kind,
                    "has_pole": has_pole,
                    "raw_00_1e9": raw[0][0],
                    "raw_negative_pivots": neg_raw,
                    "pole_quad_neg": bool(pole_quad < 0) if has_pole else False,
                    "all_projected_pivots_positive": True,
                    "ldlt_D_min_lean_scale": dec_to_qpair(Decimal(dmin_q.numerator) / Decimal(dmin_q.denominator)),
                    "ldlt_D_max_lean_scale": dec_to_qpair(Decimal(dmax_q.numerator) / Decimal(dmax_q.denominator)),
                    "ortho_lambda_min": dec_to_qpair(lam_min),
                    "ortho_lambda_min_over_h": dec_to_qpair(lam_over_h),
                    "arch_only_lambda_min": dec_to_qpair(lam_min_arch),
                    "compact_prime_tail": [0, 1],
                    "compact_arch_tail_over_lambda_min": dec_to_qpair(arch_ratio),
                    "eft_off_untapered_prime_tail_over_lambda_min": dec_to_qpair(untap_ratio),
                }
            )
            if H == 9699690:
                lower = [v for i, row in enumerate(raw) for v in row[: i + 1]]
                pan = bareiss_panel_int(proj)
                certs_19_primorial[kind] = {
                    "raw_lower_55": lower,
                    "pole_10": pole,
                    "projected_dim": len(proj),
                    "pole_quad_numerator": pole_quad if has_pole else 0,
                    "bareiss_panel_sha256": digest_obj(pan),
                    "bareiss_panel_max_bit_length": max(v.bit_length() for v in pan),
                    "all_pivots_positive": True,
                }

        # --- Compact Fejer B1 (sinc^2, T_tail === 0) ---
        h_b1, _, tbl_b1 = gH.build_compact_bspline_gram(
            bank, 10, order=1, precision=10 ** 9, pole_scale=10 ** 7, diag_sub_unit=0
        )
        h_b1_d = Decimal(h_b1.numerator) / Decimal(h_b1.denominator)
        for kind, raw, arch_only, pole in tbl_b1:
            proj = v_pole_project_int(raw, pole)
            _, piv_proj = exact_rat_ldlt(proj)
            assert all(x > 0 for x in piv_proj)
            W_orth = ortho_vpole_matrix_dec(raw, 10 ** 9, pole, prec=48)
            lam_min = dec_sym_eigvals_jacobi(W_orth, prec=44)[0]
            assert lam_min > 0
            Wa_orth = ortho_vpole_matrix_dec(arch_only, 10 ** 9, pole, prec=48)
            lam_min_arch = dec_sym_eigvals_jacobi(Wa_orth, prec=44)[0]
            assert lam_min_arch < 0
            b3_lam = next(
                Decimal(r["ortho_lambda_min"][0]) / Decimal(r["ortho_lambda_min"][1])
                for r in b3_ladder
                if r["H"] == H and r["conductor"] == kind
            )
            with localcontext() as ctx:
                ctx.prec = 45
                gain_vs_b3 = lam_min / b3_lam
            b1_ladder.append(
                {
                    "H": H,
                    "log_H": dec_to_qpair(logH_dec),
                    "h": dec_to_qpair(h_b1_d),
                    "conductor": kind,
                    "all_projected_pivots_positive": True,
                    "compact_prime_tail": [0, 1],
                    "ortho_lambda_min": dec_to_qpair(lam_min),
                    "arch_only_lambda_min": dec_to_qpair(lam_min_arch),
                    "gain_factor_over_cubic_B3": dec_to_qpair(gain_vs_b3),
                }
            )

        # --- Compact Quintic B5 (sinc^6, T_tail === 0, control for H <= 510510) ---
        if H <= 510510:
            h_b5, _, tbl_b5 = gH.build_compact_bspline_gram(
                bank, 10, order=5, precision=10 ** 12, pole_scale=10 ** 7, diag_sub_unit=0
            )
            h_b5_d = Decimal(h_b5.numerator) / Decimal(h_b5.denominator)
            for kind, raw, _, pole in tbl_b5:
                W_orth = ortho_vpole_matrix_dec(raw, 10 ** 12, pole, prec=48)
                lam_min = dec_sym_eigvals_jacobi(W_orth, prec=44)[0]
                assert lam_min > 0
                b5_ladder.append(
                    {
                        "H": H,
                        "h": dec_to_qpair(h_b5_d),
                        "conductor": kind,
                        "compact_prime_tail": [0, 1],
                        "ortho_lambda_min": dec_to_qpair(lam_min),
                    }
                )

        # --- Remedy 2A: Fixed-sigma Narrow-Core Gaussian Taper (sigma = 3/50 = 0.06, guard = 12*sigma) ---
        h_gf, sig_gf, frob_gf, tbl_gf = gH.build_gaussian_tapered_gram(
            bank, 10, sigma_rat=Fraction(3, 50), guard_sigmas=12, precision=10 ** 12, pole_scale=10 ** 7
        )
        for kind, raw, arch_only, pole in tbl_gf:
            proj = v_pole_project_int(raw, pole)
            _, piv_proj = exact_rat_ldlt(proj)
            assert all(x > 0 for x in piv_proj)
            W_orth = ortho_vpole_matrix_dec(raw, 10 ** 12, pole, prec=48)
            lam_min = dec_sym_eigvals_jacobi(W_orth, prec=44)[0]
            assert lam_min > 0
            Wa_orth = ortho_vpole_matrix_dec(arch_only, 10 ** 12, pole, prec=48)
            lam_min_arch = dec_sym_eigvals_jacobi(Wa_orth, prec=44)[0]
            if kind == "zeta":
                assert lam_min_arch < 0
            with localcontext() as ctx:
                ctx.prec = 45
                tail_over_lam = frob_gf / lam_min
            assert tail_over_lam < Decimal("1e-5")
            gauss_fixed_ladder.append(
                {
                    "H": H,
                    "h": qpair(h_gf),
                    "sigma": qpair(sig_gf),
                    "conductor": kind,
                    "all_projected_pivots_positive": True,
                    "rigorous_chebyshev_T_tail_frob": dec_to_qpair(frob_gf),
                    "ortho_lambda_min": dec_to_qpair(lam_min),
                    "arch_only_lambda_min": dec_to_qpair(lam_min_arch),
                    "T_tail_over_lambda_min": dec_to_qpair(tail_over_lam),
                    "beats_prime_tail_wall_strictly": bool(tail_over_lam < Decimal(1)),
                }
            )

        # --- Control 2B: Proportional-sigma Gaussian (sigma = h/2, guard = 10*sigma) for H <= 510510 ---
        #     Demonstrates Gaussian Fourier-pinching collapse (`GRH-GUARD-SURVEY2-05`)!
        if H <= 510510:
            h_gp, sig_gp, frob_gp, tbl_gp = gH.build_gaussian_tapered_gram(
                bank, 10, sigma_rat=None, guard_sigmas=10, prop_h_over_sig=Fraction(2, 1), precision=10 ** 18, pole_scale=10 ** 7
            )
            kind_z, raw_z, _, pole_z = tbl_gp[0]
            W_orth_gp = ortho_vpole_matrix_dec(raw_z, 10 ** 18, pole_z, prec=56)
            lam_gp = dec_sym_eigvals_jacobi(W_orth_gp, prec=52)[0]
            with localcontext() as ctx:
                ctx.prec = 50
                ratio_gp = frob_gp / abs(lam_gp) if lam_gp != 0 else Decimal("1e30")
            gauss_prop_ladder.append(
                {
                    "H": H,
                    "h": qpair(h_gp),
                    "sigma": qpair(sig_gp),
                    "conductor": kind_z,
                    "rigorous_chebyshev_T_tail_frob": dec_to_qpair(frob_gp),
                    "ortho_lambda_min_52d": dec_to_qpair(lam_gp),
                    "T_tail_over_abs_lambda_min": dec_to_qpair(ratio_gp),
                    "fails_tail_dominance": bool(lam_gp <= 0 or frob_gp >= lam_gp),
                }
            )

        # --- Full-Operator Dipole Ladder ---
        dip_rows = dip510 if H == 510510 else gH.build_dipole(bank)
        dipole_ladder.append({"H": H, "log_H": dec_to_qpair(logH_dec), "conductors": dip_rows})

    dip19 = next(d for d in dipole_ladder if d["H"] == 9699690)["conductors"]
    assert dip19[0]["full_dipole_nano"]["3/5"] < 0
    assert dip19[1]["full_dipole_nano"]["3/5"] < 0  # chi_-4 ALSO crosses < 0 at beta = 3/5 at 19#!

    return {
        "v340_H510510_exact_parity": {
            "five_grid_certs_bit_parity": v340_parity,
            "realQuad210_raw00_690455_and_pole_quad_neg": True,
            "dipole510_exact_nano": z510["full_dipole_nano"]["3/5"],
            "three_fifths_weil_floor_exact": {"E_six": qpair(six_3_5), "E_Weil_lower": qpair(weil_lb_3_5)},
        },
        "primorial_19_9699690_certs": certs_19_primorial,
        "compact_cubic_B3_ladder_25": b3_ladder,
        "compact_fejer_B1_ladder_25": b1_ladder,
        "compact_quintic_B5_control_20": b5_ladder,
        "gaussian_fixed_sigma_006_ladder_25": gauss_fixed_ladder,
        "gaussian_proportional_sigma_control_4": gauss_prop_ladder,
        "dipole_H_ladder_210_to_19primorial": dipole_ladder,
        "summary": {
            "all_25_cubic_B3_posdef_T_tail_zero": all(r["all_projected_pivots_positive"] for r in b3_ladder),
            "all_25_fejer_B1_posdef_T_tail_zero": all(r["all_projected_pivots_positive"] for r in b1_ladder),
            "all_25_gauss_fixed_posdef_and_T_tail_lt_lambda_min": all(
                r["all_projected_pivots_positive"] and r["beats_prime_tail_wall_strictly"] for r in gauss_fixed_ladder
            ),
            "fejer_B1_min_lambda_across_all_25": qpair(
                min(Fraction(*r["ortho_lambda_min"]) for r in b1_ladder)
            ),
            "fejer_B1_zeta_gain_over_B3_at_19primorial": next(
                r["gain_factor_over_cubic_B3"]
                for r in b1_ladder
                if r["H"] == 9699690 and r["conductor"] == "zeta"
            ),
            "gauss_fixed_max_T_tail_over_lambda_min_across_all_25": qpair(
                max(Fraction(*r["T_tail_over_lambda_min"]) for r in gauss_fixed_ladder)
            ),
            "eft_off_untapered_ratio_zeta_H510510": next(
                r["eft_off_untapered_prime_tail_over_lambda_min"]
                for r in b3_ladder
                if r["H"] == 510510 and r["conductor"] == "zeta"
            ),
            "eft_off_untapered_ratio_zeta_H9699690": next(
                r["eft_off_untapered_prime_tail_over_lambda_min"]
                for r in b3_ladder
                if r["H"] == 9699690 and r["conductor"] == "zeta"
            ),
            "dipole_19primorial_beta_3_5_negative_conductors": [
                r["conductor"] for r in dip19 if r["full_dipole_nano"]["3/5"] < 0
            ],
            "dipole_19primorial_zeta_3_5_nano": dip19[0]["full_dipole_nano"]["3/5"],
            "dipole_19primorial_chi4_3_5_nano": dip19[1]["full_dipole_nano"]["3/5"],
        },
    }


# ============================================================================
# SECTION 7: PAIRED `EFT-ON` VS `EFT-OFF` ABLATION SUMMARY
# ============================================================================


def build_ablation_summary(track_a1: dict, track_a2: dict, track_b: dict) -> dict:
    b3_rows = track_b["compact_cubic_B3_ladder_25"]
    b1_rows = track_b["compact_fejer_B1_ladder_25"]
    gf_rows = track_b["gaussian_fixed_sigma_006_ladder_25"]

    pole_b3 = [r for r in b3_rows if r["has_pole"]]
    assert len(pole_b3) == 15
    assert all(r["raw_negative_pivots"] == 1 and r["pole_quad_neg"] for r in pole_b3)
    assert all(Fraction(*r["arch_only_lambda_min"]) < 0 for r in b3_rows)
    assert all(Fraction(*r["arch_only_lambda_min"]) < 0 for r in b1_rows)
    gauss_arch_neg_all = sum(1 for r in gf_rows if Fraction(*r["arch_only_lambda_min"]) < 0)
    gauss_arch_neg_zeta = sum(
        1 for r in gf_rows if r["conductor"] == "zeta" and Fraction(*r["arch_only_lambda_min"]) < 0
    )
    assert gauss_arch_neg_zeta == 5

    zeta_b3 = [r for r in b3_rows if r["conductor"] == "zeta"]
    assert all(Fraction(*r["eft_off_untapered_prime_tail_over_lambda_min"]) > 1 for r in zeta_b3)

    return {
        "track_A_EFT_OFF_1_bare_factRead_scaling": {
            "EFT_OFF_pass_count_at_d3": 21 - track_a2["summary"]["eft_off_raw_fact_scale_fail_count_at_d3"],
            "EFT_OFF_pass_count_at_4d3": 21 - track_a2["summary"]["eft_off_raw_fact_scale_fail_count_at_4d3"],
            "EFT_ON_stieltjes_weyl_pass_count_at_d3": 21,
            "EFT_ON_stieltjes_weyl_pass_count_at_0_40_d3": 21,
            "eft_on_strictly_beats_eft_off": True,
        },
        "track_A_EFT_OFF_2_symmetric_c_r3_vs_asymmetric": {
            "EFT_OFF_symmetric_total_tail_boxes": track_a1["summary"]["total_tail_boxes_orig"],
            "EFT_ON_asym2_total_tail_boxes": track_a1["summary"]["total_tail_boxes_asym2_from_orig_n0"],
            "EFT_ON_asym4_total_tail_boxes": track_a1["summary"]["total_tail_boxes_asym4_from_orig_n0"],
            "EFT_ON_asym2_perr_drop_pct_range": [
                track_a1["summary"]["min_first_box_perr_drop_pct_asym2"],
                track_a1["summary"]["max_first_box_perr_drop_pct_asym2"],
            ],
            "EFT_ON_asym4_perr_drop_pct_range": [
                track_a1["summary"]["min_first_box_perr_drop_pct_asym4"],
                track_a1["summary"]["max_first_box_perr_drop_pct_asym4"],
            ],
            "eft_on_strictly_beats_eft_off": True,
        },
        "track_B_EFT_OFF_1_untapered_prime_tail_vs_compact_and_gauss": {
            "EFT_OFF_untapered_zeta_pass_count_on_B3_ladder": 0,
            "EFT_OFF_untapered_zeta_ratio_H510510": track_b["summary"]["eft_off_untapered_ratio_zeta_H510510"],
            "EFT_OFF_untapered_zeta_ratio_H9699690": track_b["summary"]["eft_off_untapered_ratio_zeta_H9699690"],
            "EFT_ON_compact_B1_pass_count_T_tail_zero": 25,
            "EFT_ON_compact_B3_pass_count_T_tail_zero": 25,
            "EFT_ON_gauss_fixed_pass_count": 25,
            "EFT_ON_gauss_fixed_max_tail_over_lambda_min": track_b["summary"][
                "gauss_fixed_max_T_tail_over_lambda_min_across_all_25"
            ],
            "eft_on_strictly_beats_eft_off": True,
        },
        "track_B_EFT_OFF_2_drop_PH_and_drop_vpole": {
            "EFT_OFF_drop_PH_arch_only_negative_count_B3": 25,
            "EFT_OFF_drop_PH_arch_only_negative_count_B1": 25,
            "EFT_OFF_drop_PH_arch_only_negative_count_gauss_zeta": gauss_arch_neg_zeta,
            "EFT_OFF_drop_PH_arch_only_negative_count_gauss_all": gauss_arch_neg_all,
            "EFT_OFF_drop_vpole_raw_indefinite_count": 15,
            "EFT_ON_full_vpole_with_PH_positive_count_all_3_kernels": 75,
            "eft_on_strictly_beats_eft_off": True,
        },
        "all_4_paired_ablations_eft_on_strictly_beats_eft_off": True,
    }


def main() -> None:
    assert __debug__
    source_hashes = {p.name: sha256(p.read_bytes()).hexdigest() for p in LEAN_SOURCES}
    bank = extend_bank_lead(9699690)
    assert len(bank) == 646029
    assert sum(1 for p in bank if p <= 210) == 46
    assert sum(1 for p in bank if p <= 2310) == 343
    assert sum(1 for p in bank if p <= 30030) == 3248
    assert sum(1 for p in bank if p <= 510510) == 42331

    track_a1 = run_track_a1()
    track_a2 = run_track_a2()
    track_b = run_track_b(bank)
    ablations = build_ablation_summary(track_a1, track_a2, track_b)

    receipt = {
        "mission": "P5-GRH-BOXES-WEIL-SURVEY-2",
        "version": "v3.45A",
        "all_checks_ok": True,
        "zero_json_floats_enforced": True,
        "scope_note": (
            "Finite-precision/finite-scale research survey and symbolic-bound discovery; "
            "global GRH/ERH closure remains OPEN and is judged solely by the Lean 4.36 kernel."
        ),
        "lean_source_sha256": source_hashes,
        "native_operator_receipts": dict(sorted(OPS.items())),
        "track_A1_95box_asymmetric_compression_and_d9_d10_front": track_a1,
        "track_A2_uniform_all_degree_jensen_of_weyl": track_a2,
        "track_B_symbolic_H_vpole_19primorial_and_taper_remedies": track_b,
        "paired_eft_on_vs_off_ablations": ablations,
    }

    assert_no_floats(receipt)
    payload = json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False) + "\n"
    RECEIPT_PATH.write_text(payload, encoding="utf-8")
    rec_sha = sha256(RECEIPT_PATH.read_bytes()).hexdigest()
    print(f"PRODUCER_OK | receipt={RECEIPT_PATH.name} | bytes={len(payload)} | sha256={rec_sha}")


if __name__ == "__main__":
    main()
