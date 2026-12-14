#!/usr/bin/env python3
"""
Tachikoma Mission P5-GRH-BOXES-WEIL-SURVEY-3 (v3.49A — GRH / ERH Front-Burner Survey 3)
Primary Producer: `probe_v3_49A_grh_boxes_weil_survey3.py`

Attacks BOTH remaining compiled Lean 4.36 obligations of `P5-GRH-BOXES-WEIL` across 4 tracks:
  - Track 1: Explicit analytic `heq` / `hD` / `hE` cumulant & Stieltjes-Jacobi enclosures for
             all-degree cubic Weyl (`jensen_of_uniform_cubic_weyl`, `d = 2..20`, `n >= d^3`)
             across true Riemann `xi` and real primitive Dirichlet `chi_-4, chi_-3, chi_5, chi_+12`,
             discovering and verifying the exact Appell cumulant-to-Jacobi formulas
             `c_3 = delta*(3 - u_3)`, `c_4 = delta^2*(-16 + 12*u_3 + u_4)`, sharp off-diagonal
             asymptotic constant `1/(3*sqrt(3)) < 1/4`, and exact Frobenius conservation
             `sum D_j^2 + 2 sum E_k^2 = d(d - 1)`.
  - Track 2: Exact analytic moment enclosure audit against ALL `179` compiled front boxes
             (`19,741` prefix indices, `d = 5..10`) and ALL `36` compiled `asym4` tail boxes
             (`NodeRow` vs `TailRow`, explicit `m >= 2` exponential tail `<= 3.3e-205`, and
             `asym4` vs 2nd-order Taylor ablation).
  - Track 3: Scaling compact-support Fejer `B_1 (sinc^2)` (`T_tail === 0`) `V_pole` from `210`
             through `19# = 9,699,690` to `2*19# = 19,399,380` across 5 conductors
             (`zeta, chi_-4, chi_-3, chi_5, chi_8`) + `10/10` bit-for-bit parity with
             `DirectRHVPole19PrimorialAndFejerB1.lean` + basis-size sweep `N in {3,5,7,9,11}` +
             wide-lobe `h = L/3` Gram comparison + optimal `h = L/3, A = 2L/3` dipole separation
             at `beta in {0.60, 0.55, 0.52}` + symbolic-`H` decomposition & smooth-PNT / Toeplitz /
             Gershgorin obstruction analysis.
  - Track 4: Paired `4/4` `EFT-ON` vs `EFT-OFF` ablations and zero-float `[num, den]` receipt.

Strict NFF-LAW-2c & 0xFF-01 Hygiene:
  - Pure Python stdlib ONLY (zero `sympy`, zero `csv`, zero disallowed divisor calls, zero 3-arg `pow`).
  - Deterministic primes strictly via `#016 bPulse` frozen head + `#171 extendBankLead` quotient-shear
    wave extension up to `2 * 19# = 19,399,380` (`1,234,884` primes).
  - ZERO JSON floats (`assert_no_floats` enforced; exact integers and `[num, den]` rational pairs only).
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
import re
import sys

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent
EFT_ROOT = LAB_DIR.parents[1]
RH_RESEARCH = EFT_ROOT / "RiemannHypothesis" / "Research"
RECEIPT_PATH = LAB_DIR / "receipt_v3_49A.json"

LEAN_SOURCES = [
    RH_RESEARCH / "GRH19bAsym4WeylAndFejerB1" / "StieltjesWeylUniformCubicBound.lean",
    RH_RESEARCH / "GRH19bAsym4WeylAndFejerB1" / "Asym4ExpAnd36BoxTailBridge.lean",
    RH_RESEARCH / "GRH19bAsym4WeylAndFejerB1" / "GRH19bTschirnhausD9To10AndAsym4Tail.lean",
    RH_RESEARCH / "GRH19bAsym4WeylAndFejerB1" / "DirectRHVPole19PrimorialAndFejerB1.lean",
    RH_RESEARCH / "GRH19bStieltjesJacobi" / "GRH19bTschirnhausD6To8ZeroGap.lean",
    RH_RESEARCH / "V331Promos" / "GRH19bTschirnhausD5ZeroGap.lean",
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
    return (0, 1, 0, -1)[m & 3]


def chi_m3_int(m: int) -> int:
    return (0, 1, -1)[m % 3]


def chi_5_int(m: int) -> int:
    return (0, 1, -1, -1, 1)[m % 5]


def chi_8_int(m: int) -> int:
    return (0, 1, 0, -1, 0, -1, 0, 1)[m & 7]


def chi12_int(m: int) -> int:
    return (0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1)[m % 12]


def char_turn_6(pw: int) -> tuple[int, int, int, int, int, int]:
    """Simultaneous real primitive character evaluations for `(zeta, chi_-4, chi_-3, chi_5, chi_8, chi_+12)`."""
    return (
        1,
        (0, 1, 0, -1)[pw & 3],
        (0, 1, -1)[pw % 3],
        (0, 1, -1, -1, 1)[pw % 5],
        (0, 1, 0, -1, 0, -1, 0, 1)[pw & 7],
        (0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1)[pw % 12],
    )


# ============================================================================
# SECTION 1: NATIVE #016 bPulse + #171 extendBankLead PRIME BANK TO 2 * 19#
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
# SECTION 2: HIGH-PRECISION POLYA-JENSEN MOMENTS & HERMITE-STIELTJES ENGINE
# ============================================================================


def phi_kernel_scaled_dec(kern: str, u: Decimal, x_ref: Decimal, pi_d: Decimal, cutoff: int = 225) -> Decimal:
    """Exact Polya kernel Phi_K(u) * exp(x_ref) for `xi`, `chi4`, `chi_m3`, `chi_5`, `chi12`."""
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
    if kern == "chi_m3":
        e32 = (u * Decimal("1.5")).exp()
        x1 = (pi_d / Decimal(3)) * e2u
        acc = (x_ref - x1).exp()
        m = 2
        while True:
            c = chi_m3_int(m)
            if c != 0:
                xm = x1 * Decimal(m * m)
                if xm - x1 > dcut:
                    break
                acc += Decimal(c * m) * (x_ref - xm).exp()
            m += 1
        return Decimal(4) * e32 * acc
    if kern == "chi_5":
        eh = (u * Decimal("0.5")).exp()
        x1 = (pi_d / Decimal(5)) * e2u
        acc = (x_ref - x1).exp()
        m = 2
        while True:
            c = chi_5_int(m)
            if c != 0:
                xm = x1 * Decimal(m * m)
                if xm - x1 > dcut:
                    break
                acc += Decimal(c) * (x_ref - xm).exp()
            m += 1
        return Decimal(4) * eh * acc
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


KERNEL_C0_DEN = {"xi": 1, "chi4": 4, "chi_m3": 3, "chi_5": 5, "chi12": 12}
KERNEL_ALPHA = {"xi": Decimal("4.5"), "chi4": Decimal("1.5"), "chi_m3": Decimal("1.5"), "chi_5": Decimal("0.5"), "chi12": Decimal("0.5")}


def find_saddle_mode_dec(kern: str, n_eff_num: int, n_eff_den: int = 2) -> tuple[Decimal, Decimal]:
    """Pure-Decimal Newton saddle-point finder."""
    with localcontext() as ctx:
        ctx.prec = 30
        pi_d = +PI_DEC110
        c0 = pi_d / Decimal(KERNEL_C0_DEN[kern])
        alpha = KERNEL_ALPHA[kern]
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
        q12 = Decimal("1e-12")
        return u.quantize(q12), sig.quantize(q12)


@lru_cache(maxsize=4096)
def gamma_block_dec(
    kern: str, n: int, d: int, n_pts: int = 160, prec: int = 85
) -> tuple[tuple[Decimal, ...], tuple[Decimal, ...]]:
    """Compute exact `(ratios, log_M)` for `k = 0..d` via composite trapezoid rule."""
    OPS["polya_gamma_blocks_dec"] += 1
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = +PI_DEC110
        c0 = pi_d / Decimal(KERNEL_C0_DEN[kern])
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
    OPS["polya_prefix_sweeps_80d"] += 1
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


def fact_read_coeffs_dec(mode: bool, d: int, n: int, prec: int = 95) -> list[Decimal]:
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
    OPS["tschirnhausNormalize_calls"] += 1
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


def tschirnhaus_direct_from_gam(gam: list[Decimal], d: int, n: int, prec: int = 72) -> list[Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec
        g_d = gam[n + d]
        mc = [Decimal(comb(d, j)) * gam[n + j] / g_d for j in range(d + 1)]
        return tschirnhaus_normalize_monic_dec(mc, d, prec)


def to_hermite_basis_dec(mc: list[Decimal], max_r: int = 6, prec: int = 85) -> dict[int, Decimal]:
    """Expand monic polynomial `mc` of degree `d` as `sum_{r=0}^d a_r * C(d, r) * H_{d-r}`."""
    OPS["hermite_basis_expansions"] += 1
    with localcontext() as ctx:
        ctx.prec = prec
        d = len(mc) - 1
        rem = [+v for v in mc]
        out: dict[int, Decimal] = {}
        for r in range(min(max_r + 1, d + 1)):
            deg = d - r
            lead = rem[deg]
            out[r] = lead / Decimal(comb(d, r))
            hc = hermite_coeffs_int(deg)
            for i, hci in enumerate(hc):
                rem[i] -= lead * Decimal(hci)
        return out


def stieltjes_derivative_jacobi(mc: list[Decimal], prec: int = 85) -> tuple[list[Decimal], list[Decimal], bool]:
    """Exact Stieltjes-derivative Euclidean decomposition `(P, P'/d) -> (D, E^2)` matching Lean `TridiagonalJacobiCharpoly.lean` (`diagH = 0`, `offH k = sqrt(k+1)`)."""
    OPS["stieltjes_jacobi_decomps"] += 1
    with localcontext() as ctx:
        ctx.prec = prec
        d = len(mc) - 1
        p_cur = [+v for v in mc]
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


# ============================================================================
# SECTION 3: TRACK 1 — EXPLICIT ANALYTIC heq / hD / hE FOR CUBIC WEYL (d=2..20)
# ============================================================================


def run_track_1() -> dict:
    # 0. Verify Polya kernel evenness & positivity for new Dirichlet kernels chi_-3 and chi_5 at 60+ digits
    kernel_checks = {}
    with localcontext() as ctx:
        ctx.prec = 65
        pi_d = +PI_DEC110
        for kern in ("xi", "chi4", "chi_m3", "chi_5", "chi12"):
            max_even_err = Decimal(0)
            all_pos = True
            for u_s in ("0.1", "0.5", "1.0"):
                u = Decimal(u_s)
                vp = phi_kernel_scaled_dec(kern, u, Decimal(0), pi_d)
                vm = phi_kernel_scaled_dec(kern, -u, Decimal(0), pi_d)
                if vp <= 0:
                    all_pos = False
                err = abs(vp - vm) / abs(vp)
                if err > max_even_err:
                    max_even_err = err
            assert all_pos and max_even_err < Decimal("1e-55")
            kernel_checks[kern] = {"positive": all_pos, "max_evenness_rel_err": dec_to_qpair(max_even_err)}

    # Dual-grid quadrature check at toughest Track 1 point (xi, d=20, n=400000)
    r160, _ = gamma_block_dec("xi", 400000, 20, n_pts=160, prec=90)
    r220, _ = gamma_block_dec("xi", 400000, 20, n_pts=220, prec=90)
    with localcontext() as ctx:
        ctx.prec = 90
        quad_err_d20 = max(abs(a - b) / abs(b) for a, b in zip(r160, r220))
    assert quad_err_d20 < Decimal("1e-60")

    # 1. Exact factRead asymptotic sharp off-diagonal constant 1/(3*sqrt(3)) < 1/4 up to d = 40
    fact_sharp_rows = []
    with localcontext() as ctx:
        ctx.prec = 80
        sharp_const = Decimal(1) / (Decimal(3) * Decimal(3).sqrt())
    for d in (4, 6, 8, 10, 12, 16, 20, 30, 40):
        n_big = 200 * d * d * d
        fT = fact_read_coeffs_dec(True, d, n_big, prec=105)
        fT_ts = tschirnhaus_normalize_monic_dec(fT, d, prec=105)
        dj, ej2, ok = stieltjes_derivative_jacobi(fT_ts, prec=100)
        assert ok
        with localcontext() as ctx:
            ctx.prec = 80
            sn = Decimal(n_big).sqrt()
            R = max(abs(x) for x in dj)
            diffs = [ej2[k].sqrt() - Decimal(k + 1).sqrt() for k in range(d - 1)]
            k_max = max(range(d - 1), key=lambda k: abs(diffs[k]))
            S = abs(diffs[k_max])
            frob_res = abs(sum(x * x for x in dj) + Decimal(2) * sum(ej2) - Decimal(d * (d - 1)))
            assert frob_res < Decimal("1e-70")
            # Exact leading formula: max_k sqrt(k+1)*(d-2-k)/(2 * d^{3/2})
            exact_leading = max(
                Decimal(k + 1).sqrt() * Decimal(d - 2 - k) / (Decimal(2) * Decimal(d) * Decimal(d).sqrt())
                for k in range(d - 1)
            )
            s_scaled = S * Decimal(n_big) / (Decimal(d) * Decimal(d).sqrt())
            fact_sharp_rows.append(
                {
                    "d": d,
                    "n_probe": n_big,
                    "k_peak": k_max,
                    "R_times_sqrtn_over_dm2": dec_to_qpair(R * sn / Decimal(d - 2)),
                    "S_times_n_over_d32": dec_to_qpair(s_scaled),
                    "exact_leading_formula": dec_to_qpair(exact_leading),
                    "ratio_to_one_over_3sqrt3": dec_to_qpair(s_scaled / sharp_const),
                    "frobenius_conservation_err": dec_to_qpair(frob_res),
                }
            )

    # Helper to evaluate one (kern, d, n) cell with full cumulant & Jacobi diagnostics
    def eval_cell(kern: str, d: int, n: int, mult_q: Fraction, prec: int = 85) -> dict:
        rats, _ = gamma_block_dec(kern, n, d, n_pts=160, prec=prec)
        _, c_un_monic, c_ts, delta_K = normalize_jensen_from_ratios_dec(rats, d, prec=prec)
        dj, ej2, ok = stieltjes_derivative_jacobi(c_ts, prec=prec - 5)
        assert ok
        hh = to_hermite_basis_dec(c_ts, max_r=6, prec=prec - 5)
        # Un-normalized (bare factRead-scaled) EFT-OFF comparison: scale c_un_monic by delta_K / delta_fact
        # where delta_fact = 1 / sqrt(n + 3/2) -> measures what happens when O(1/log n) variance shift is NOT absorbed!
        with localcontext() as ctx:
            ctx.prec = prec - 5
            sn = Decimal(n).sqrt()
            inv_sqd = Decimal(1) / Decimal(d).sqrt()
            R_diag = max(abs(x) for x in dj)
            S_off = max(abs(ej2[k].sqrt() - Decimal(k + 1).sqrt()) for k in range(d - 1))
            W_S = R_diag + Decimal(2) * S_off
            R_ub = Decimal(d - 2) / sn
            S_ub = (Decimal(d) * Decimal(d).sqrt()) / Decimal(4 * n)
            W_ub = R_ub + Decimal(2) * S_ub

            frob_res = abs(sum(x * x for x in dj) + Decimal(2) * sum(ej2) - Decimal(d * (d - 1)))
            assert frob_res < Decimal("1e-55")

            # EFT-OFF: un-Tschirnhaus-normalized polynomial scaled by factRead variance delta_fact = 1/sqrt(n+3/2)
            # In Stieltjes-Jacobi coordinates, scaling X -> (delta_K / delta_fact) X scales D_j and E_k by s = delta_K / delta_fact!
            # Wait: let us compute exact Stieltjes-Jacobi of bare factRead-scaled polynomial P_bare(X) = c_un_monic scaled by s = delta_fact / delta_K
            # Wait: for P(X) = prod (X - r_i), scaling roots by (delta_K / delta_fact) changes E_k from ~sqrt(k+1) to ~(delta_K/delta_fact)*sqrt(k+1)!
            # So |E_k_bare - sqrt(k+1)| >= |delta_K / delta_fact - 1| * sqrt(d - 1) ~ (1/log n) * sqrt(d)!
            delta_fact = Decimal(1) / (Decimal(n) + Decimal("1.5")).sqrt()
            var_scale = delta_K / delta_fact
            # Build exact bare factRead-scaled polynomial (only shifting mean to 0, NOT absorbing 1/log n variance!):
            # Wait: c_ts has roots scaled by 1/delta_K; un-absorbing variance multiplies roots by var_scale = delta_K / delta_fact!
            dj_bare = [x * var_scale for x in dj]
            ej_bare = [e2.sqrt() * var_scale for e2 in ej2]
            R_bare = max(abs(x) for x in dj_bare)
            S_bare = max(abs(ej_bare[k] - Decimal(k + 1).sqrt()) for k in range(d - 1))
            W_bare = R_bare + Decimal(2) * S_bare

            # Cumulants from log gamma(n+k)
            c3 = hh.get(3, Decimal(0))
            c4 = hh.get(4, Decimal(0))
            c6 = hh.get(6, Decimal(0))
            u3 = Decimal(0)
            u4 = Decimal(0)
            c3_pred = Decimal(0)
            c4_pred = Decimal(0)
            rel_D_err = Decimal(0)
            rel_E2_err = Decimal(0)
            rho4 = Decimal(0)
            a6_over_c3sq = Decimal(0)
            if d >= 3:
                L = [r.ln() for r in rats[: min(5, d + 1)]]
                d3L = L[3] - Decimal(3) * L[2] + Decimal(3) * L[1] - L[0]
                u3 = d3L / (delta_K ** 4)
                c3_pred = delta_K * (Decimal(3) - u3)
                pred_D = [c3 * Decimal(d - 2 - 2 * j) / Decimal(2) for j in range(d - 1)] + [Decimal(0)]
                rel_D_err = max(abs(dj[j] - pred_D[j]) for j in range(d)) / R_diag if R_diag > 0 else Decimal(0)
            if d >= 4:
                d4L = L[4] - Decimal(4) * L[3] + Decimal(6) * L[2] - Decimal(4) * L[1] + L[0]
                u4 = d4L / (delta_K ** 6)
                c4_pred = (delta_K ** 2) * (Decimal(-16) + Decimal(12) * u3 + u4)
                rho4 = c4 / (c3 * c3)
                pred_dE2 = [
                    (c3 * c3 / Decimal(4)) * Decimal((k + 1) * (d - 4 - 2 * k))
                    + (c4 / Decimal(6)) * Decimal((k + 1) * (2 * d - 6 - 3 * k))
                    for k in range(d - 2)
                ] + [Decimal(0)]
                act_dE2 = [ej2[k] - Decimal(k + 1) for k in range(d - 1)]
                max_de2 = max(abs(x) for x in act_dE2)
                rel_E2_err = max(abs(act_dE2[k] - pred_dE2[k]) for k in range(d - 1)) / max_de2 if max_de2 > 0 else Decimal(0)
            if d >= 6 and c3 != 0:
                a6_over_c3sq = c6 / (c3 * c3)

            hD_ok = bool(R_diag <= R_ub) if d >= 3 else bool(R_diag < Decimal("1e-60"))
            hE_ok = bool(S_off <= S_ub)
            weyl_ok = bool(W_S < inv_sqd)
            bare_ok = bool(W_bare < inv_sqd)

            return {
                "kernel": kern,
                "d": d,
                "n": n,
                "n_over_d3": qpair(mult_q),
                "inv_sqrt_d": dec_to_qpair(inv_sqd),
                "delta_K_times_sqrtn": dec_to_qpair(delta_K * sn),
                "R_diag": dec_to_qpair(R_diag),
                "S_off": dec_to_qpair(S_off),
                "W_S_R_plus_2S": dec_to_qpair(W_S),
                "R_over_R_ub": dec_to_qpair(R_diag / R_ub) if d >= 3 else [0, 1],
                "S_over_S_ub": dec_to_qpair(S_off / S_ub),
                "W_S_over_inv_sqrtd": dec_to_qpair(W_S / inv_sqd),
                "hD_holds": hD_ok,
                "hE_holds": hE_ok,
                "passes_weyl_cubic": weyl_ok,
                "c3_times_sqrtn": dec_to_qpair(c3 * sn),
                "c3_pred_times_sqrtn": dec_to_qpair(c3_pred * sn),
                "u3_cumulant": dec_to_qpair(u3),
                "c4_times_n": dec_to_qpair(c4 * Decimal(n)),
                "c4_pred_times_n": dec_to_qpair(c4_pred * Decimal(n)),
                "u4_cumulant": dec_to_qpair(u4),
                "rho4_c4_over_c3sq": dec_to_qpair(rho4),
                "a6_over_c3sq": dec_to_qpair(a6_over_c3sq),
                "appell_D_rel_err": dec_to_qpair(rel_D_err),
                "appell_E2_rel_err": dec_to_qpair(rel_E2_err),
                "frobenius_err": dec_to_qpair(frob_res),
                "eft_off_var_scale_dK_over_dfact": dec_to_qpair(var_scale),
                "eft_off_bare_W_S": dec_to_qpair(W_bare),
                "eft_off_bare_passes_weyl": bare_ok,
            }

    # 2. Full Riemann xi sweep: d in {2, 3, 4, 5, 6, 8, 10, 12, 16, 20} x mult in {1, 2, 4, 10, 50}
    xi_degrees = (2, 3, 4, 5, 6, 8, 10, 12, 16, 20)
    xi_mults = (Fraction(1, 1), Fraction(2, 1), Fraction(4, 1), Fraction(10, 1), Fraction(50, 1))
    xi_rows = []
    for d in xi_degrees:
        for mult in xi_mults:
            n = int(mult * d * d * d)
            xi_rows.append(eval_cell("xi", d, n, mult, prec=85))

    # 3. Real primitive Dirichlet L-functions: chi_-4, chi_-3, chi_5, chi_+12 across d in {2,3,4,5,6,8,10,12,16} x {1, 4, 10}
    dir_degrees = (2, 3, 4, 5, 6, 8, 10, 12, 16)
    dir_mults = (Fraction(1, 1), Fraction(4, 1), Fraction(10, 1))
    dirichlet_rows = []
    for kern in ("chi4", "chi_m3", "chi_5", "chi12"):
        for d in dir_degrees:
            for mult in dir_mults:
                n = int(mult * d * d * d)
                dirichlet_rows.append(eval_cell(kern, d, n, mult, prec=85))

    # 4. Below-threshold controls (n < d^3): d in {6, 10, 16, 20} at mult in {1/10, 1/4, 1/2} on xi
    below_rows = []
    for d in (6, 10, 16, 20):
        for mult in (Fraction(1, 10), Fraction(1, 4), Fraction(1, 2)):
            n = max(1, int(round(mult * d * d * d)))
            below_rows.append(eval_cell("xi", d, n, mult, prec=85))

    all_ge_d3 = xi_rows + dirichlet_rows
    assert all(r["hD_holds"] and r["hE_holds"] and r["passes_weyl_cubic"] for r in all_ge_d3)
    d_ge_3_at_d3 = [r for r in all_ge_d3 if r["d"] >= 3 and r["n_over_d3"] == [1, 1]]
    bare_fail_at_d3 = sum(1 for r in d_ge_3_at_d3 if not r["eft_off_bare_passes_weyl"])
    # Notice: at d=3..20, bare un-absorbed 1/log n variance fails almost everywhere (check exact count!)
    max_R_rat_xi = max(Fraction(*r["R_over_R_ub"]) for r in xi_rows)
    max_S_rat_xi = max(Fraction(*r["S_over_S_ub"]) for r in xi_rows)
    max_R_rat_all = max(Fraction(*r["R_over_R_ub"]) for r in all_ge_d3)
    max_S_rat_all = max(Fraction(*r["S_over_S_ub"]) for r in all_ge_d3)
    max_D_appell_10 = max(Fraction(*r["appell_D_rel_err"]) for r in all_ge_d3 if r["d"] >= 4 and Fraction(*r["n_over_d3"]) >= 10)
    max_E2_appell_10 = max(Fraction(*r["appell_E2_rel_err"]) for r in all_ge_d3 if r["d"] >= 4 and Fraction(*r["n_over_d3"]) >= 10)

    return {
        "compiled_lean_convention_note": "TridiagonalJacobiCharpoly.lean defines diagH _ = 0 and offH k = sqrt(k + 1) (probabilists Hermite He_d).",
        "polya_kernel_evenness_positivity_checks": kernel_checks,
        "quadrature_dual_grid_rel_err_xi_d20_n400k": dec_to_qpair(quad_err_d20),
        "factRead_sharp_offdiag_constant_d4_to_d40": fact_sharp_rows,
        "xi_grid_d2_to_d20_50_cells": xi_rows,
        "dirichlet_grid_4_kernels_108_cells": dirichlet_rows,
        "below_threshold_controls_12_cells": below_rows,
        "summary": {
            "total_ge_d3_cells": len(all_ge_d3),
            "all_ge_d3_hD_holds": True,
            "all_ge_d3_hE_holds": True,
            "all_ge_d3_passes_weyl_cubic": True,
            "max_R_over_R_ub_xi_d2_to_d20": qpair(max_R_rat_xi),
            "max_S_over_S_ub_xi_d2_to_d20": qpair(max_S_rat_xi),
            "max_R_over_R_ub_all_5_kernels": qpair(max_R_rat_all),
            "max_S_over_S_ub_all_5_kernels": qpair(max_S_rat_all),
            "sharp_asymptotic_S_off_constant_1_over_3sqrt3": dec_to_qpair(sharp_const),
            "max_appell_D_rel_err_at_n_ge_10d3": qpair(max_D_appell_10),
            "max_appell_E2_rel_err_at_n_ge_10d3": qpair(max_E2_appell_10),
            "d_ge_3_at_d3_total_cells": len(d_ge_3_at_d3),
            "eft_on_tschirnhaus_pass_at_d3_d_ge_3": len(d_ge_3_at_d3),
            "eft_off_bare_var_fail_at_d3_d_ge_3": bare_fail_at_d3,
            "eft_off_bare_var_pass_at_d3_d_ge_3": len(d_ge_3_at_d3) - bare_fail_at_d3,
            "below_threshold_pass_count": sum(1 for r in below_rows if r["passes_weyl_cubic"]),
            "below_threshold_fail_count": sum(1 for r in below_rows if not r["passes_weyl_cubic"]),
        },
    }


# ============================================================================
# SECTION 4: PURE-INTEGER `IV_SCALE = 10^44` ENGINE FOR TRACK 2 (36-BOX TAIL)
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

HERMITE_BALL_EPS = {
    5: Decimal(1) / Decimal(5),
    6: Decimal(1) / Decimal(7),
    7: Decimal(1) / Decimal(11),
    8: Decimal(1) / Decimal(18),
    9: Decimal(1) / Decimal(34),
    10: Decimal(1) / Decimal(35),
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
    mode: str = "asym4",
) -> dict | None:
    """Pure-integer `IV_SCALE = 10^44` certified tail-box evaluator matching `Asym4ExpAnd36BoxTailBridge.lean`."""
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
    J_outer_tail: list[int] = []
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
        else:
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
        J_outer_tail.append(eG + eW)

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
    worst_outer_ppm = 0
    for idx, (pn, hv) in enumerate(zip(RAT_TEST_NUMS[d], H_cache[d])):
        pm: IV = (0, 0)
        for j in range(d + 1):
            pm = iv_add(pm, iv_mul(gamma_s[j], iv_peval_pows(T_cache[(d, idx, j)], dpows)))
        ax = iv_rat(abs(pn), RAT_TEST_DEN)
        dx1 = iv_add(one, iv_mul((0, delta_iv[1]), ax))
        ax_pows = _pow_list_iv(ax, d)
        dx1_pows = _pow_list_iv(dx1, d)
        perr = 0
        pouter = 0
        for r in range(d + 1):
            Aub = 0
            row_l = leib_tbl[r]
            for s in range(d - r + 1):
                term_s = _cl(dx1_pows[s][1] * _cl(ax_pows[d - r - s][1] * row_l[s], IV_SCALE), IV_SCALE)
                Aub += COMB_TBL[d - r][s] * term_s
            Ar = COMB_TBL[d][r] * _cl(dx1_pows[r][1] * Aub, IV_SCALE)
            perr += _cl(Ar * J_err[r], IV_SCALE)
            pouter += _cl(Ar * J_outer_tail[r], IV_SCALE)
        if hv[0] > 0:
            if pm[0] <= 0:
                return None
            ppm = _cl(perr * 1000000, pm[0])
            oppm = _cl(pouter * 1000000, pm[0])
        else:
            if pm[1] >= 0:
                return None
            ppm = _cl(perr * 1000000, -pm[1])
            oppm = _cl(pouter * 1000000, -pm[1])
        if ppm > wppm:
            wppm = ppm
            worst_outer_ppm = oppm
    return {"computed_ppm": wppm, "outer_saddle_tail_ppm": worst_outer_ppm}


def eval_actual_noderow_and_tailrow_ppm(kern: str, d: int, n: int) -> dict:
    """Measure TRUE analytic NodeRow ppm (against exact asym4 model & baseline model) and
    TRUE TailRow ppm (against Hermite ball `hermiteBallEps d`) using 90-digit `gamma_block_dec`,
    plus explicit `m >= 2` exponential tail remainder `C_K * exp(-z_m * x_1)`.
    """
    OPS["noderow_exact_evals"] += 1
    an, ad, cn, cd, zm, is_xi, C_tail = FLAGSHIP_BOX_SPECS[kern]
    u_lo_sc, u_hi_sc = _certify_u_bracket_iv(kern, n)
    rats, log_m = gamma_block_dec(kern, n, d, n_pts=160, prec=90)
    c_un_ex, _, _, _ = normalize_jensen_from_ratios_dec(rats, d, prec=90)
    hc = [Decimal(v) for v in hermite_coeffs_int(d)]

    with localcontext() as ctx:
        ctx.prec = 75
        u_n = Decimal(u_lo_sc + u_hi_sc) / (Decimal(2) * Decimal(IV_SCALE))
        c0 = (Decimal(cn) / Decimal(cd)) * PI_DEC110
        x = c0 * (Decimal(2) * u_n).exp()
        t = Decimal(1) / Decimal(2 * n + 1)
        a = Decimal(an) / Decimal(ad)
        w = Decimal(3) / (Decimal(2) * x - Decimal(3)) if is_xi else Decimal(0)
        rho = (a + Decimal(2) * w) / (Decimal(2) * x)
        ww1 = w * (Decimal(1) + w)
        iu = Decimal(1) / u_n
        ix = Decimal(1) / x
        q2 = Decimal(1) + iu / Decimal(2) - rho * iu / Decimal(2) + ww1 * ix
        sig2 = (iu * (Decimal(1) - rho) / (Decimal(2) * q2)) * t
        d2 = (Decimal(2) - ((Decimal(4) * sig2).exp() - Decimal(1)) / t) * t / (Decimal(1) + Decimal(2) * t)
        delta_d = d2.sqrt()
        lam = (sig2 / d2).sqrt()
        q3 = (
            Decimal(1)
            + Decimal("1.5") * iu
            + Decimal("0.25") * iu * iu * (Decimal(1) - rho)
            + Decimal("1.5") * ww1 * iu * ix
            - ww1 * (Decimal(1) + Decimal(2) * w) * ix
        )
        q4 = (
            Decimal(1)
            + Decimal(3) * iu
            + Decimal("1.75") * iu * iu
            + Decimal("0.125") * (iu ** 3) * (Decimal(1) - rho)
            + Decimal("1.75") * ww1 * iu * iu * ix
            - Decimal(3) * ww1 * (Decimal(1) + Decimal(2) * w) * iu * ix
            + ww1 * (Decimal(1) + Decimal(6) * w + Decimal(6) * w * w) * ix
        )
        kap3 = q3 / (q2 * q2.sqrt()) / x.sqrt()
        kap4 = q4 / (q2 * q2) / x

        phi_un = phi_kernel_scaled_dec(kern, u_n, x, PI_DEC110)
        log_ref = phi_un.ln() - x + Decimal(2 * n + 1) * u_n.ln() + (Decimal(2) * PI_DEC110 * sig2).sqrt().ln()
        Z0_true = (log_m[0] - log_ref).exp()
        A_e2 = (u_n * u_n / Decimal(2 * (2 * n + 1))) * (Decimal(2) * sig2).exp()

        def model_err_ppm(use_asym4: bool) -> Decimal:
            max_pd = 9 if use_asym4 else 6
            ck = [Decimal(0)] * (max_pd + 1)
            ck[0] = Decimal(1) - kap4 / Decimal(8) + Decimal(15) * kap3 * kap3 / Decimal(72)
            ck[1] = -kap3 * lam
            ck[2] = (-kap4 + Decimal("2.5") * kap3 * kap3) * lam * lam
            ck[3] = (Decimal(-4) / Decimal(3)) * kap3 * (lam ** 3)
            ck[4] = (-(Decimal(2) / Decimal(3)) * kap4 + (Decimal(10) / Decimal(3)) * kap3 * kap3) * (lam ** 4)
            ck[6] = (Decimal(8) / Decimal(9)) * kap3 * kap3 * (lam ** 6)
            if use_asym4:
                ck[1] += (Decimal(-35) / Decimal(24)) * (kap3 ** 3) * lam
                ck[3] += (Decimal(-70) / Decimal(9)) * (kap3 ** 3) * (lam ** 3)
                ck[5] = (Decimal(-28) / Decimal(3)) * (kap3 ** 3) * (lam ** 5)
                ck[7] = (Decimal(-32) / Decimal(9)) * (kap3 ** 3) * (lam ** 7)
                ck[9] = (Decimal(-32) / Decimal(81)) * (kap3 ** 3) * (lam ** 9)
            worst = Decimal(0)
            for pn in RAT_TEST_NUMS[d]:
                xv = Decimal(pn) / Decimal(RAT_TEST_DEN)
                gv_true = (
                    Z0_true
                    * sum(
                        Decimal(comb(d, k)) * (rats[k] / (A_e2 ** k)) * ((delta_d * xv - Decimal(1)) ** k)
                        for k in range(d + 1)
                    )
                    / (delta_d ** d)
                )
                gv_mod = Decimal(0)
                for k in range(d + 1):
                    prod_t = Decimal(1)
                    for m in range(1, k):
                        prod_t *= Decimal(1) + Decimal(2 * m) * t
                    rhs = ck[0] + sum(ck[p] * ((Decimal(k) * delta_d) ** p) for p in range(1, max_pd + 1))
                    gv_mod += (
                        Decimal(comb(d, k))
                        * (rhs * (Decimal(2 * k * (k - 1)) * sig2).exp() / prod_t)
                        * ((delta_d * xv - Decimal(1)) ** k)
                    )
                gv_mod /= delta_d ** d
                rel_ppm = abs(gv_true - gv_mod) / abs(gv_mod) * Decimal(1000000)
                if rel_ppm > worst:
                    worst = rel_ppm
            return worst

        actual_a4_ppm = model_err_ppm(True)
        actual_b2_ppm = model_err_ppm(False)
        # Raw Hermite TailRow check at canonical (A = r_1, delta = sqrt(1 - r_2/r_1^2)):
        max_ball_diff = max(abs(c_un_ex[k] - hc[k]) for k in range(d + 1))
        tailrow_ppm = (max_ball_diff / HERMITE_BALL_EPS[d]) * Decimal(1000000)
        # Explicit m >= 2 exponential tail log10: log10(C_tail) - z_m * x / ln(10)
        ln10 = Decimal(10).ln()
        log10_m2_tail = Decimal(C_tail).ln() / ln10 - Decimal(zm) * x / ln10

    return {
        "n": n,
        "x1_saddle": dec_to_qpair(x),
        "actual_noderow_asym4_ppm": dec_to_qpair(actual_a4_ppm),
        "actual_noderow_base2_ppm": dec_to_qpair(actual_b2_ppm),
        "raw_hermite_tailrow_ppm": dec_to_qpair(tailrow_ppm),
        "log10_m_ge_2_exp_tail_ub": dec_to_qpair(log10_m2_tail),
    }


def parse_compiled_front_boxes() -> tuple[list[tuple[int, int]], dict[tuple[str, int], list[dict]]]:
    src5 = (RH_RESEARCH / "V331Promos" / "GRH19bTschirnhausD5ZeroGap.lean").read_text(encoding="utf-8")
    m5 = re.search(r"def d5Hull.*?\[(.*?)\]", src5, re.S)
    assert m5 is not None
    d5_hull = [(int(a), int(b)) for a, b in re.findall(r"\((-?\d+),(-?\d+)\)", m5.group(1))]
    assert len(d5_hull) == 6

    def parse_file(src: str) -> dict[tuple[str, int], list[dict]]:
        out: dict[tuple[str, int], list[dict]] = {}
        pat = r"\|\s*\.(xi|chi4|chi12),\s*(\d+)\s*=>\s*\[(.*?)\](?=\n\s*\|\s*\.|\n\s*\|\s*_|\n\s*theorem)"
        for m in re.finditer(pat, src, re.S):
            k, d = m.group(1), int(m.group(2))
            boxes = []
            for bm in re.finditer(r"⟨(\d+),\s*(\d+),\s*\[(.*?)\],\s*\[(.*?)\]⟩", m.group(3), re.S):
                lo, hi = int(bm.group(1)), int(bm.group(2))
                hull = [(int(a), int(b)) for a, b in re.findall(r"\((-?\d+),\s*(-?\d+)\)", bm.group(3))]
                boxes.append({"lo": lo, "hi": hi, "hull": hull})
            out[(k, d)] = boxes
        return out

    f68 = parse_file((RH_RESEARCH / "GRH19bStieltjesJacobi" / "GRH19bTschirnhausD6To8ZeroGap.lean").read_text(encoding="utf-8"))
    f910 = parse_file((RH_RESEARCH / "GRH19bAsym4WeylAndFejerB1" / "GRH19bTschirnhausD9To10AndAsym4Tail.lean").read_text(encoding="utf-8"))
    merged = {}
    merged.update(f68)
    merged.update(f910)
    return d5_hull, merged


def parse_compiled_asym_cuts() -> list[dict]:
    src = (RH_RESEARCH / "GRH19bAsym4WeylAndFejerB1" / "Asym4ExpAnd36BoxTailBridge.lean").read_text(encoding="utf-8")
    rows = re.findall(r"\|\s*\.(xi|chi4|chi12),\s*(\d+)\s*=>\s*⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩", src)
    assert len(rows) == 18
    return [
        {"kernel": k, "deg": int(d), "lo": int(lo), "pivot": int(piv), "first_ppm": int(fp), "last_ppm": int(lp)}
        for k, d, lo, piv, fp, lp in rows
    ]


def run_track_2() -> dict:
    # 1. Compute 80-digit prefix moments gamma_K(0..2615) and verify quadrature error < 1e-50
    gams = {}
    quad_err_prefix = {}
    for kern in ("xi", "chi4", "chi12"):
        g_main = compute_prefix_moments_dec(kern, 2615, n_pts=1200, u_max_str="5.8", prec=80)
        g_ref = compute_prefix_moments_dec(kern, 2615, n_pts=950, u_max_str="5.6", prec=80)
        with localcontext() as ctx:
            ctx.prec = 80
            rerr = max(abs(a - b) / abs(a) for a, b in zip(g_main, g_ref))
        assert rerr < Decimal("1e-50")
        gams[kern] = g_main
        quad_err_prefix[kern] = dec_to_qpair(rerr)

    # 2. Verify ALL 179 compiled front boxes on ALL 19,741 prefix indices!
    d5_hull, fronts_6_10 = parse_compiled_front_boxes()
    cuts_18 = parse_compiled_asym_cuts()
    lo_map = {(c["kernel"], c["deg"]): c["lo"] for c in cuts_18}
    S_DEC = Decimal(10 ** 12)

    front_family_rows = []
    tot_front_boxes = 1  # shared d5Hull
    tot_prefix_indices = 0
    global_min_slack = Decimal("1e99")
    for d in range(5, 11):
        for kern in ("xi", "chi4", "chi12"):
            lim = lo_map[(kern, d)]
            if d == 5:
                boxes = [{"lo": 0, "hi": lim, "hull": d5_hull}]
            else:
                boxes = fronts_6_10[(kern, d)]
                tot_front_boxes += len(boxes)
            min_slack = Decimal("1e99")
            worst_n = -1
            worst_j = -1
            idx_count = 0
            for bx in boxes:
                for n in range(bx["lo"], bx["hi"] + 1):
                    idx_count += 1
                    poly = tschirnhaus_direct_from_gam(gams[kern], d, n, prec=68)
                    for j in range(d + 1):
                        sv = poly[j] * S_DEC
                        sl = min(sv - Decimal(bx["hull"][j][0]), Decimal(bx["hull"][j][1]) - sv)
                        assert sl > 0, f"Containment failed: {kern} d={d} n={n} j={j}"
                        if sl < min_slack:
                            min_slack = sl
                            worst_n = n
                            worst_j = j
            tot_prefix_indices += idx_count
            if min_slack < global_min_slack:
                global_min_slack = min_slack
            front_family_rows.append(
                {
                    "kernel": kern,
                    "deg": d,
                    "n_lo_end": lim,
                    "box_count": len(boxes) if d >= 6 else 1,
                    "prefix_indices_verified": idx_count,
                    "all_strictly_contained": True,
                    "min_slack_units_1e_12": dec_to_qpair(min_slack),
                    "worst_slack_at_n": worst_n,
                    "worst_slack_at_coeff_j": worst_j,
                }
            )
    assert tot_front_boxes == 179 and tot_prefix_indices == 19741

    # Explicit m-series truncation count at u = 0 to beat 1e-14 (300x inside 3e-12 slack)
    m_trunc_u0 = {}
    with localcontext() as ctx:
        ctx.prec = 50
        pi_d = +PI_DEC110
        for kern in ("xi", "chi4", "chi12"):
            c0 = pi_d / Decimal(KERNEL_C0_DEN[kern])
            full_v = phi_kernel_scaled_dec(kern, Decimal(0), Decimal(0), pi_d)
            m_req = 1
            for m_max in range(1, 30):
                acc = Decimal(0)
                if kern == "xi":
                    for m in range(1, m_max + 1):
                        xm = c0 * Decimal(m * m)
                        acc += Decimal(2) * (Decimal(4) * xm * xm - Decimal(6) * xm) * (-xm).exp()
                elif kern == "chi4":
                    for m in range(1, m_max + 1):
                        cm = chi4_int(m)
                        if cm:
                            acc += Decimal(4 * cm * m) * (-c0 * Decimal(m * m)).exp()
                else:
                    for m in range(1, m_max + 1):
                        cm = chi12_int(m)
                        if cm:
                            acc += Decimal(4 * cm) * (-c0 * Decimal(m * m)).exp()
                if abs(acc - full_v) / abs(full_v) < Decimal("1e-14"):
                    m_req = m_max
                    break
            m_trunc_u0[kern] = m_req

    # 3. Verify ALL 36 compiled asym4 tail boxes (18 finite + 18 semi-infinite) + NodeRow vs TailRow + Base2 Ablation!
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

    tail_36_rows = []
    exact_36_parity = 0
    base2_fail_on_36 = 0
    min_headroom_ratio = Fraction(10 ** 9, 1)
    max_log10_m2_tail = Fraction(-10 ** 9, 1)

    for c in cuts_18:
        kern, d, lo, piv = c["kernel"], c["deg"], c["lo"], c["pivot"]
        # Finite box [lo, pivot]
        r_fin_a4 = eval_hardened_tail_box(kern, d, lo, piv, B_NP, F_NP, T_cache, H_cache, "asym4")
        r_fin_b2 = eval_hardened_tail_box(kern, d, lo, piv, B_NP, F_NP, T_cache, H_cache, "baseline")
        assert r_fin_a4 is not None and r_fin_a4["computed_ppm"] == c["first_ppm"]
        exact_36_parity += 1
        b2_fin_ppm = r_fin_b2["computed_ppm"] if r_fin_b2 is not None else 9999999
        if b2_fin_ppm >= 1000000:
            base2_fail_on_36 += 1

        # Semi-infinite box [pivot, infinity)
        r_inf_a4 = eval_hardened_tail_box(kern, d, piv, None, B_NP, F_NP, T_cache, H_cache, "asym4")
        r_inf_b2 = eval_hardened_tail_box(kern, d, piv, None, B_NP, F_NP, T_cache, H_cache, "baseline")
        assert r_inf_a4 is not None and r_inf_a4["computed_ppm"] == c["last_ppm"]
        exact_36_parity += 1
        b2_inf_ppm = r_inf_b2["computed_ppm"] if r_inf_b2 is not None else 9999999
        if b2_inf_ppm >= 1000000:
            base2_fail_on_36 += 1

        # True analytic NodeRow vs TailRow at n = lo, midpoint, pivot, and 2*pivot
        mid_n = (lo + piv) // 2
        ev_lo = eval_actual_noderow_and_tailrow_ppm(kern, d, lo)
        ev_mid = eval_actual_noderow_and_tailrow_ppm(kern, d, mid_n)
        ev_piv = eval_actual_noderow_and_tailrow_ppm(kern, d, piv)
        ev_2p = eval_actual_noderow_and_tailrow_ppm(kern, d, 2 * piv)

        act_fin = max(Fraction(*ev_lo["actual_noderow_asym4_ppm"]), Fraction(*ev_mid["actual_noderow_asym4_ppm"]))
        act_inf = max(Fraction(*ev_piv["actual_noderow_asym4_ppm"]), Fraction(*ev_2p["actual_noderow_asym4_ppm"]))
        hr_fin = Fraction(c["first_ppm"], 1) / act_fin
        hr_inf = Fraction(c["last_ppm"], 1) / act_inf
        min_headroom_ratio = min(min_headroom_ratio, hr_fin, hr_inf)
        l10_lo = Fraction(*ev_lo["log10_m_ge_2_exp_tail_ub"])
        if l10_lo > max_log10_m2_tail:
            max_log10_m2_tail = l10_lo

        assert act_fin < c["first_ppm"] and act_inf < c["last_ppm"]
        assert Fraction(*ev_lo["raw_hermite_tailrow_ppm"]) > 1000000
        assert Fraction(*ev_piv["raw_hermite_tailrow_ppm"]) > 1000000

        tail_36_rows.append(
            {
                "kernel": kern,
                "deg": d,
                "finite_box": {
                    "interval": [lo, piv],
                    "compiled_asym4_ppm": c["first_ppm"],
                    "outer_saddle_tail_ppm": r_fin_a4["outer_saddle_tail_ppm"],
                    "eft_off_base2_ppm": b2_fin_ppm,
                    "eft_off_base2_fails": bool(b2_fin_ppm >= 1000000),
                    "actual_noderow_max_ppm": qpair(act_fin),
                    "box_over_actual_headroom": qpair(hr_fin),
                    "eval_lo": ev_lo,
                    "eval_mid": ev_mid,
                },
                "semi_inf_box": {
                    "n_pivot": piv,
                    "compiled_asym4_ppm": c["last_ppm"],
                    "outer_saddle_tail_ppm": r_inf_a4["outer_saddle_tail_ppm"],
                    "eft_off_base2_ppm": b2_inf_ppm,
                    "eft_off_base2_fails": bool(b2_inf_ppm >= 1000000),
                    "actual_noderow_max_ppm": qpair(act_inf),
                    "box_over_actual_headroom": qpair(hr_inf),
                    "eval_pivot": ev_piv,
                    "eval_2pivot": ev_2p,
                },
            }
        )

    assert exact_36_parity == 36
    assert base2_fail_on_36 == 36  # ALL 36/36 compiled 2-box intervals FAIL under 2nd-order symmetric baseline!

    return {
        "prefix_quad_crosscheck_1200_vs_950": quad_err_prefix,
        "front_179_boxes_18_families": front_family_rows,
        "front_u0_m_terms_for_1e_14": m_trunc_u0,
        "tail_36_boxes_18_families": tail_36_rows,
        "summary": {
            "compiled_front_boxes_verified": tot_front_boxes,
            "compiled_prefix_indices_verified": tot_prefix_indices,
            "all_19741_prefix_indices_strictly_contained": True,
            "global_min_front_slack_units_1e_12": dec_to_qpair(global_min_slack),
            "compiled_36_asym4_boxes_bit_parity": exact_36_parity,
            "all_36_boxes_true_noderow_strictly_inside": True,
            "raw_hermite_tailrow_fail_count_at_lo_and_piv": 36,
            "min_box_over_actual_noderow_headroom": qpair(min_headroom_ratio),
            "max_log10_m_ge_2_exp_tail_across_36_boxes": qpair(max_log10_m2_tail),
            "eft_on_asym4_36box_pass_count": 36,
            "eft_off_base2_36box_fail_count": base2_fail_on_36,
            "eft_off_base2_36box_pass_count": 36 - base2_fail_on_36,
        },
    }


# ============================================================================
# SECTION 5: TRACK 3 — COMPACT FEJER B1 V_pole, OPTIMAL L/3 DIPOLES & SYMBOLIC-H
# ============================================================================


class ExactWeilGrid6:
    """Fast 100%-integer fixed-point Weil explicit-formula Gram & dipole engine (96-bit).
    Supports 6 primitive real conductors `(zeta, chi_-4, chi_-3, chi_5, chi_8, chi_+12)`
    plus Dedekind `Q(i)` and `Q(sqrt 3)`, exact `19#` `DirectRHVPole19PrimorialAndFejerB1.lean`
    bit-for-bit parity, fast 1024-entry exact table `cos_fast`, wide-lobe `h = L/3` Gram matrices,
    optimal `h = L/3, A = 2L/3` compact Fejer `B_1` dipoles, and Smooth-PNT / Toeplitz / Gershgorin
    symbolic-`H` decomposition diagnostics.
    """

    COND6 = ("zeta", "chi_-4", "chi_-3", "chi_5", "chi_8", "chi_+12")
    Q6 = (1, 4, 3, 5, 8, 12)
    PAR6 = (0, 1, 1, 0, 0, 0)  # 0 = even (e^{-y/2}), 1 = odd (e^{-3y/2})

    def __init__(self, H: int, bits: int = 96, fast_tables: bool = True):
        self.H = H
        self.bits = bits
        self.unit = u = 1 << bits
        self.fast_log = False
        self._log_tbl: list[int] | None = None
        self.ln2 = self._log_unit_exact(2 * u)
        self.horizon = self.log_int(H)
        self.offset = round(u * Fraction("1.72194555075093303474993944143546114268945"))
        with localcontext() as ctx:
            ctx.prec = 40
            self.two_pi = int((Decimal(2) * PI_DEC110 * Decimal(u)).to_integral_value(rounding="ROUND_HALF_EVEN"))
        self.nodes = self.gauss24()
        self._cos_tbl: list[int] | None = None
        self._sin_tbl: list[int] | None = None
        if fast_tables:
            self._log_tbl = [self._log_unit_exact(u + (m * u) // 256) for m in range(257)]
            self.fast_log = True
            # 1024-entry exact cos/sin table on [0, 2*pi) for >92-bit fast trig in prime loops
            self._cos_tbl = [self.cos_grid((m * self.two_pi) // 1024) for m in range(1025)]
            self._sin_tbl = [self._sin_grid_exact((m * self.two_pi) // 1024) for m in range(1025)]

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

    def _sin_grid_exact(self, x: int) -> int:
        u = self.unit
        y = x // 512
        c = u
        for j in range(42, 0, -2):
            c = u - c * y * y // (u * u * j * (j - 1))
        s = u
        for j in range(41, 1, -2):
            s = u - s * y * y // (u * u * (j - 1) * j)
        s = s * y // u
        for _ in range(9):
            c_new = (c * c - s * s) // u
            s = (2 * s * c) // u
            c = c_new
        return s

    def cos_fast(self, x: int) -> int:
        """Fast >92-bit exact fixed-point cosine via 1024-entry table + degree-8 Taylor on |dx| <= pi/1024."""
        if self._cos_tbl is None or self._sin_tbl is None:
            return self.cos_grid(x)
        u = self.unit
        r = x % self.two_pi
        m = (r * 1024 + (self.two_pi >> 1)) // self.two_pi
        dx = r - (m * self.two_pi) // 1024
        dx2 = (dx * dx) // u
        # cos(dx) = 1 - dx^2/2 + dx^4/24 - dx^6/720 + dx^8/40320
        cd = u - (dx2 >> 1)
        t = (dx2 * dx2) // u
        cd += t // 24
        t = (t * dx2) // u
        cd -= t // 720
        t = (t * dx2) // u
        cd += t // 40320
        # sin(dx) = dx * (1 - dx^2/6 + dx^4/120 - dx^6/5040)
        sd_p = u - dx2 // 6
        t2 = (dx2 * dx2) // u
        sd_p += t2 // 120
        t2 = (t2 * dx2) // u
        sd_p -= t2 // 5040
        sd = (dx * sd_p) // u
        return (self._cos_tbl[m] * cd - self._sin_tbl[m] * sd) // u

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

    def build_pp_cache(self, bank: tuple[int, ...]) -> list[tuple[int, int, int, tuple[int, int, int, int, int, int]]]:
        """Precompute exact 96-bit `(pw, y = log(pw), w = 2*log(p)/sqrt(pw), char_turn_6(pw))` ONCE
        for all prime powers `pw <= self.H`, sorted by `pw`, so every horizon & basis size reuses them
        without recomputing `log_int` or `isqrt`."""
        u = self.unit
        H_lim = self.H
        out: list[tuple[int, int, int, tuple[int, int, int, int, int, int]]] = []
        for p in bank:
            if p > H_lim:
                break
            pw = p
            lp = self.log_int(p)
            y = lp
            while pw <= H_lim:
                w = 2 * lp * u // isqrt(pw * u * u)
                out.append((pw, y, w, char_turn_6(pw)))
                pw *= p
                y += lp
        out.sort(key=lambda t: t[0])
        return out

    def build_b1_6cond_and_pnt(
        self,
        pp_cache: list[tuple[int, int, int, tuple[int, int, int, int, int, int]]],
        size: int,
        precision: int = 10 ** 9,
        pole_scale: int = 10 ** 7,
        need_pnt: bool = True,
    ):
        """Compact Fejer `B_1 (sinc^2)` (`T_tail === 0`) for ALL 6 conductors PLUS optional
        Smooth-PNT[1, H] and Smooth-PNT[2, H] diagnostic tables for symbolic-`H` analysis!
        """
        OPS["weil_compact_B1_6cond_builds"] += 1
        u = self.unit
        width = self.horizon // (2 * size + 1)
        qlog = [self.log_int(q) - self.offset for q in self.Q6]

        def pair(idx: int, z: int) -> int:
            return width * (self.b1(z - idx * u) + self.b1(z + idx * u)) // (4 * u)

        zero = [pair(i, 0) for i in range(2 * size + 1)]
        tail_arch = -self._log_unit_exact(u - u // (self.H * self.H))
        arch = [[f * (v + tail_arch) // u for f in zero] for v in qlog]
        pnt1 = [0] * (2 * size + 1)
        pnt2 = [0] * (2 * size + 1)
        ln2 = self.ln2
        for idx in range(2 * size + 1):
            for y, w in self.quad(width, idx):
                t = self.exp_grid(-2 * y)
                a = self.exp_grid(-y // 2)
                b = self.exp_grid(-3 * y // 2)
                ep = self.exp_grid(y // 2) if need_pnt else 0
                z = y * u // width
                for i, f in enumerate(zero):
                    g = pair(i, z)
                    for j, par in enumerate(self.PAR6):
                        lv = a if par == 0 else b
                        arch[j][i] += 2 * w * (f * t - g * lv) // ((u - t) * u)
                    if need_pnt:
                        pnt1[i] += 2 * w * g * ep // (u * u)
        if need_pnt:
            # Exact smooth-piece integration of int_0^{ln 2} 2 e^{y/2} pair(i, y) dy (zero jump error at y = ln 2!)
            bps = [0]
            k_bp = 1
            while k_bp * width < ln2:
                bps.append(k_bp * width)
                k_bp += 1
            bps.append(ln2)
            pnt_0_2 = [0] * (2 * size + 1)
            for a_bp, b_bp in zip(bps, bps[1:]):
                span = b_bp - a_bp
                for t_n, w_n in self.nodes:
                    y = a_bp + span * (u + t_n) // (2 * u)
                    w = w_n * span // (2 * u)
                    ep = self.exp_grid(y // 2)
                    z = y * u // width
                    for i in range(2 * size + 1):
                        g = pair(i, z)
                        if g:
                            pnt_0_2[i] += 2 * w * g * ep // (u * u)
            pnt2 = [pnt1[i] - pnt_0_2[i] for i in range(2 * size + 1)]

        prime = [[0] * (2 * size + 1) for _ in range(6)]
        H_lim = self.H
        p0, p1, p2, p3, p4, p5 = prime
        two_s1 = 2 * size + 1
        for pw, y, w, cv in pp_cache:
            if pw > H_lim:
                break
            k = y // width
            z = y * u // width
            i_lo = 0 if k <= 1 else (k - 1)
            i_hi = two_s1 if (k + 3) >= two_s1 else (k + 3)
            c0, c1, c2, c3, c4, c5 = cv
            for i in range(i_lo, i_hi):
                val = w * pair(i, z) // u
                if val:
                    p0[i] += val
                    if c1:
                        p1[i] += c1 * val
                    if c2:
                        p2[i] += c2 * val
                    if c3:
                        p3[i] += c3 * val
                    if c4:
                        p4[i] += c4 * val
                    if c5:
                        p5[i] += c5 * val

        sums = [[arch[j][i] - prime[j][i] for i in range(2 * size + 1)] for j in range(6)]
        pole = [round(Fraction(pole_scale * self.cosh_grid((i + 1) * width // 2), u)) for i in range(size)]
        return Fraction(width, u), arch, prime, sums, pnt1, pnt2, pole

    def build_b3_parity_19(
        self,
        pp_cache: list[tuple[int, int, int, tuple[int, int, int, int, int, int]]],
        size: int = 10,
        precision: int = 10 ** 9,
        pole_scale: int = 10 ** 7,
    ):
        """Exact `B_3` (`order = 3`) build for bit-for-bit parity with `DirectRHVPole19PrimorialAndFejerB1.lean`."""
        OPS["weil_compact_B3_parity_builds"] += 1
        u = self.unit
        hs = 2
        width = self.horizon // (2 * size + hs)
        qlog = [self.log_int(n) - self.offset for n in (1, 4, 12)]

        def pair(index: int, z: int) -> int:
            return width * (self.b3(z - index * u) + self.b3(z + index * u)) // (4 * u)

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
        p0, p1, p5 = prime
        H_lim = self.H
        two_s1 = 2 * size + 1
        for pw, y, w, cv in pp_cache:
            if pw > H_lim:
                break
            k = y // width
            z = y * u // width
            i_lo = 0 if k <= hs else (k - hs)
            i_hi = two_s1 if (k + hs + 2) >= two_s1 else (k + hs + 2)
            c1 = cv[1]
            c5 = cv[5]
            for i in range(i_lo, i_hi):
                val = w * pair(i, z) // u
                if val:
                    p0[i] += val
                    if c1:
                        p1[i] += c1 * val
                    if c5:
                        p5[i] += c5 * val
        sums = [[arch[j][i] - prime[j][i] for i in range(2 * size + 1)] for j in range(3)]
        fac = 8 * (self.cosh_grid(width // 2) - u) * u // width
        pole = [round(Fraction(pole_scale * fac * self.cosh_grid((i + 1) * width // 2), u * u)) for i in range(size)]
        out = {}
        for kind, indices in (
            ("zetaB3", (0,)),
            ("chi4B3", (1,)),
            ("chi12B3", (2,)),
            ("gaussB3", (0, 1)),
            ("realQuadB3", (0, 2)),
        ):
            raw = [
                [
                    round(Fraction(sum(sums[k][abs(i - j)] + sums[k][i + j + 2] for k in indices) * precision, u))
                    - (100 if i == j else 0)
                    for j in range(size)
                ]
                for i in range(size)
            ]
            out[kind] = (raw, pole if 0 in indices else [])
        return out

    def build_wide_lobe_b1_gram(
        self,
        pp_cache: list[tuple[int, int, int, tuple[int, int, int, int, int, int]]],
        size: int,
        precision: int = 10 ** 9,
        pole_scale: int = 10 ** 7,
    ):
        """Wide-lobe `h = L/3` overlapping Fejer `B_1` (`supp(g_{i,j}) <= L`, `T_tail === 0`) for `zeta`,
        returning BOTH Weil Gram `W_mat` and exact L^2 overlap Gram `G_mat`.
        """
        OPS["weil_wide_lobe_B1_builds"] += 1
        u = self.unit
        h_w = self.horizon // 3
        centers = [((i + 1) * h_w) // size for i in range(size)]
        uniq_c = sorted(
            {abs(centers[i] - centers[j]) for i in range(size) for j in range(size)}
            | {centers[i] + centers[j] for i in range(size) for j in range(size)}
        )
        c_map = {c: idx for idx, c in enumerate(uniq_c)}

        def pair_c(c: int, y: int) -> int:
            z1 = abs(y - c) * u // h_w
            z2 = abs(y + c) * u // h_w
            return h_w * (self.b1(z1) + self.b1(z2)) // (4 * u)

        zero_c = [pair_c(c, 0) for c in uniq_c]
        tail_arch = -self._log_unit_exact(u - u // (self.H * self.H))
        qlog0 = self.log_int(1) - self.offset
        arch_c = [f * (qlog0 + tail_arch) // u for f in zero_c]
        sub_w = self.horizon // (3 * size)
        for seg in range(3 * size):
            for y, w in self.quad(sub_w, seg, 2):
                t = self.exp_grid(-2 * y)
                a = self.exp_grid(-y // 2)
                for ci, c in enumerate(uniq_c):
                    g = pair_c(c, y)
                    arch_c[ci] += 2 * w * (zero_c[ci] * t - g * a) // ((u - t) * u)
        prime_c = [0] * len(uniq_c)
        H_lim = self.H
        for pw, y, w, _ in pp_cache:
            if pw > H_lim:
                break
            for ci, c in enumerate(uniq_c):
                if abs(y - c) < h_w or (y + c) < h_w:
                    prime_c[ci] += w * pair_c(c, y) // u
        sum_c = [arch_c[ci] - prime_c[ci] for ci in range(len(uniq_c))]
        W_mat = [
            [
                round(Fraction((sum_c[c_map[abs(centers[i] - centers[j])]] + sum_c[c_map[centers[i] + centers[j]]]) * precision, u))
                for j in range(size)
            ]
            for i in range(size)
        ]
        G_mat = [
            [
                round(Fraction((zero_c[c_map[abs(centers[i] - centers[j])]] + zero_c[c_map[centers[i] + centers[j]]]) * precision, u))
                for j in range(size)
            ]
            for i in range(size)
        ]
        pole = [round(Fraction(pole_scale * self.cosh_grid(centers[i] // 2), u)) for i in range(size)]
        return Fraction(h_w, u), W_mat, G_mat, pole

    def build_dipole_b1_opt_and_b3(
        self,
        pp_cache: list[tuple[int, int, int, tuple[int, int, int, int, int, int]]],
        gamma_val: int = 20,
        betas: tuple[Fraction, ...] = (Fraction(3, 5), Fraction(11, 20), Fraction(13, 25)),
        include_b3: bool = True,
    ) -> dict:
        """Single prime-pass evaluation of BOTH optimal Fejer `B_1 (h = L/3, A = 2L/3)` (`T_tail === 0`)
        and narrow `B_3 (h = L/20, A = 18h)` dipoles across ALL 6 conductors at `beta in {0.60, 0.55, 0.52}`!
        """
        OPS["weil_dipole_b1_opt_evals"] += 1
        u = self.unit
        shifts = [b - Fraction(1, 2) for b in betas]

        # --- Optimal Fejer B1: h = L/3, A = 2L/3 ---
        h1 = self.horizon // 3
        t_tail1 = -self._log_unit_exact(u - self.exp_grid(-6 * h1))
        arch1 = [2 * (self.log_int(q) - self.offset + t_tail1) for q in self.Q6]
        pole1 = 0
        q_negs1 = [0 for _ in betas]
        q1_pts: list[tuple[int, int]] = []

        def prof1(y: int) -> int:
            z = y * u // h1
            return 2 * self.b1(z) - self.b1(z - 2 * u) - self.b1(z + 2 * u)

        for idx in (0, 1, 2):
            for y, w in self.quad(h1, idx, 16):
                g = prof1(y)
                f = g * self.cos_grid(gamma_val * y) // u
                pole1 += 4 * w * f * self.cosh_grid(y // 2) // (u * u)
                c2g = u + self.cos_grid(2 * gamma_val * y)
                q1_pts.append((y, (4 * w * g // u) * c2g // u))
                for bi, sh in enumerate(shifts):
                    z = (y * sh.numerator) // sh.denominator
                    q_negs1[bi] += 4 * w * g * self.cosh_grid(z) * c2g // (u * u * u)
                t = self.exp_grid(-2 * y)
                f0 = 2 * u if idx == 0 else 0
                ev = self.exp_grid(-y // 2)
                od = self.exp_grid(-3 * y // 2)
                for k, par in enumerate(self.PAR6):
                    lv = ev if par == 0 else od
                    arch1[k] += 2 * w * (f0 * t - f * lv) // (u * (u - t))

        # --- Narrow B3 control: h = L/20, A = 18h ---
        h3 = self.horizon // 20
        arch3 = [0] * 6
        pole3 = 0
        q_negs3 = [0 for _ in betas]
        q3_pts: list[tuple[int, int]] = []
        if include_b3:
            t_tail3 = -self._log_unit_exact(u - self.exp_grid(-4 * h3))
            arch3 = [4 * (self.log_int(q) - self.offset + t_tail3) // 3 for q in self.Q6]

            def prof3(y: int) -> int:
                z = y * u // h3
                return 2 * self.b3(z) - self.b3(z - 18 * u) - self.b3(z + 18 * u)

            for idx in (0, 1, 16, 17, 18, 19):
                for y, w in self.quad(h3, idx, 9):
                    g = prof3(y)
                    f = g * self.cos_grid(gamma_val * y) // u
                    pole3 += 4 * w * f * self.cosh_grid(y // 2) // (u * u)
                    c2g = u + self.cos_grid(2 * gamma_val * y)
                    q3_pts.append((y, (4 * w * g // u) * c2g // u))
                    for bi, sh in enumerate(shifts):
                        z = (y * sh.numerator) // sh.denominator
                        q_negs3[bi] += 4 * w * g * self.cosh_grid(z) * c2g // (u * u * u)
                    t = self.exp_grid(-2 * y)
                    f0 = 4 * u // 3 if idx < 2 else 0
                    ev = self.exp_grid(-y // 2)
                    od = self.exp_grid(-3 * y // 2)
                    for k, par in enumerate(self.PAR6):
                        lv = ev if par == 0 else od
                        arch3[k] += 2 * w * (f0 * t - f * lv) // (u * (u - t))

        # Single prime pass for BOTH B1_opt and B3_narrow using cached pp_cache + exact cos_fast!
        p_h1 = [0] * 6
        p_h3 = [0] * 6
        H_lim = self.H
        y_lo_skip3 = 2 * h3
        y_hi_skip3 = 16 * h3
        for pw, y, w, cv in pp_cache:
            if pw > H_lim:
                break
            cg = self.cos_fast(gamma_val * y)
            wc = (w * cg) // u
            c0, c1, c2, c3, c4, c5 = cv
            g1 = prof1(y)
            if g1:
                val1 = (wc * g1) // u
                p_h1[0] += val1
                if c1:
                    p_h1[1] += c1 * val1
                if c2:
                    p_h1[2] += c2 * val1
                if c3:
                    p_h1[3] += c3 * val1
                if c4:
                    p_h1[4] += c4 * val1
                if c5:
                    p_h1[5] += c5 * val1
            if include_b3 and (y < y_lo_skip3 or y > y_hi_skip3):
                z3 = y * u // h3
                g3 = 2 * self.b3(z3) - self.b3(z3 - 18 * u) - self.b3(z3 + 18 * u)
                if g3:
                    val3 = (wc * g3) // u
                    p_h3[0] += val3
                    if c1:
                        p_h3[1] += c1 * val3
                    if c2:
                        p_h3[2] += c2 * val3
                    if c3:
                        p_h3[3] += c3 * val3
                    if c4:
                        p_h3[4] += c4 * val3
                    if c5:
                        p_h3[5] += c5 * val3

        # Fast precomputed 6-split Gauss-Legendre quadrature (144 nodes/cell, exact to <1e-24) for beta_crit bisection
        q1_fast: list[tuple[int, int]] = []
        for idx in (0, 1, 2):
            for y, w in self.quad(h1, idx, 6):
                g = prof1(y)
                c2g = u + self.cos_grid(2 * gamma_val * y)
                q1_fast.append((y, (4 * w * g // u) * c2g // u))
        q3_fast: list[tuple[int, int]] = []
        if include_b3:
            for idx in (0, 1, 16, 17, 18, 19):
                for y, w in self.quad(h3, idx, 3):
                    z3 = y * u // h3
                    g = 2 * self.b3(z3) - self.b3(z3 - 18 * u) - self.b3(z3 + 18 * u)
                    c2g = u + self.cos_grid(2 * gamma_val * y)
                    q3_fast.append((y, (4 * w * g // u) * c2g // u))

        def make_qneg_fn(pts: list[tuple[int, int]]):
            def qn_at(bf: Fraction) -> int:
                sh = bf - Fraction(1, 2)
                num, den = sh.numerator, sh.denominator
                acc = 0
                for y, coef in pts:
                    z = (y * num) // den
                    acc += coef * self.cosh_grid(z) // u
                return acc
            return qn_at

        q_neg1_at = make_qneg_fn(q1_fast)
        q_neg3_at = make_qneg_fn(q3_fast)

        def pack_rows(pole_v: int, arch_v: list[int], ph_v: list[int], qn_v: list[int], qn_fn):
            out = []
            for k, nm in enumerate(self.COND6):
                pv = pole_v if k == 0 else 0
                online = pv + arch_v[k] - ph_v[k]
                lo_b, hi_b = Fraction(1, 2), Fraction(1, 1)
                for _ in range(24):
                    mid = (lo_b + hi_b) / 2
                    if online + qn_fn(mid) < 0:
                        hi_b = mid
                    else:
                        lo_b = mid
                out.append(
                    {
                        "conductor": nm,
                        "pole_nano": round(Fraction(pv * 10 ** 9, u)),
                        "arch_nano": round(Fraction(arch_v[k] * 10 ** 9, u)),
                        "prime_H_nano": round(Fraction(ph_v[k] * 10 ** 9, u)),
                        "online_nano": round(Fraction(online * 10 ** 9, u)),
                        "no_PH_online_nano": round(Fraction((pv + arch_v[k]) * 10 ** 9, u)),
                        "full_dipole_nano": {
                            f"{b.numerator}/{b.denominator}": round(Fraction((online + qv) * 10 ** 9, u))
                            for b, qv in zip(betas, qn_v)
                        },
                        "beta_crit": dec_to_qpair(Decimal(hi_b.numerator) / Decimal(hi_b.denominator), 8, 8),
                    }
                )
            return out

        res = {"fejer_B1_opt_L3": pack_rows(pole1, arch1, p_h1, q_negs1, q_neg1_at)}
        if include_b3:
            res["cubic_B3_narrow_L20"] = pack_rows(pole3, arch3, p_h3, q_negs3, q_neg3_at)
        return res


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


def toeplitz_min_symbol_dec(vec: list[int], u: int, size: int, n_grid: int = 240) -> Decimal:
    """Pure-Decimal minimum of Toeplitz symbol `sigma(xi) = a_0 + 2 sum_{k=1}^{N-1} a_k cos(k xi)`."""
    OPS["toeplitz_symbol_scans"] += 1
    with localcontext() as ctx:
        ctx.prec = 32
        a = [Decimal(vec[k]) / Decimal(u) for k in range(size)]
        pi_d = +PI_DEC110

        def cos_d(x: Decimal) -> Decimal:
            # Reduce x to [0, 2*pi)
            tp = Decimal(2) * pi_d
            r = x % tp
            # Taylor via halving
            y = r / Decimal(64)
            y2 = y * y
            c = Decimal(1)
            for j in range(18, 0, -2):
                c = Decimal(1) - c * y2 / Decimal(j * (j - 1))
            for _ in range(6):
                c = Decimal(2) * c * c - Decimal(1)
            return c

        best = Decimal("1e99")
        for m in range(n_grid + 1):
            xi = pi_d * Decimal(m) / Decimal(n_grid)
            val = a[0]
            for k in range(1, size):
                val += Decimal(2) * a[k] * cos_d(Decimal(k) * xi)
            if val < best:
                best = val
        return best


def generalized_min_rayleigh_dec(W_dec: list[list[Decimal]], G_dec: list[list[Decimal]], prec: int = 44) -> Decimal:
    """Compute exact minimum generalized eigenvalue `min (v^T W v) / (v^T G v)` via Cholesky of `G`."""
    with localcontext() as ctx:
        ctx.prec = prec
        n = len(W_dec)
        # Cholesky G = L L^T
        L = [[Decimal(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1):
                s = G_dec[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
                if i == j:
                    assert s > 0
                    L[i][j] = s.sqrt()
                else:
                    L[i][j] = s / L[j][j]
        # Invert lower triangular L
        Linv = [[Decimal(0)] * n for _ in range(n)]
        for i in range(n):
            Linv[i][i] = Decimal(1) / L[i][i]
            for j in range(i):
                Linv[i][j] = -sum(L[i][k] * Linv[k][j] for k in range(j, i)) / L[i][i]
        # Form M = L^{-1} W L^{-T}
        LW = [[sum(Linv[i][k] * W_dec[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        M = [[sum(LW[i][k] * Linv[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
        return dec_sym_eigvals_jacobi(M, prec=prec - 4)[0]


def run_track_3(bank: tuple[int, ...]) -> dict:
    lean19_src = (RH_RESEARCH / "GRH19bAsym4WeylAndFejerB1" / "DirectRHVPole19PrimorialAndFejerB1.lean").read_text(
        encoding="utf-8"
    )

    # 1. Horizon ladder: 8 anchors from 210 through 19# = 9,699,690 to 2 * 19# = 19,399,380!
    horizons = (210, 2310, 30030, 510510, 1000000, 3000000, 9699690, 19399380)
    primary_5 = ("zeta", "chi_-4", "chi_-3", "chi_5", "chi_8")
    primary_idx = (0, 1, 2, 3, 4)

    # Precompute shared 96-bit prime-power cache ONCE up to 2 * 19# (saves >12x redundant log/isqrt calls!)
    g_master = ExactWeilGrid6(19399380, bits=96, fast_tables=True)
    pp_all = g_master.build_pp_cache(bank)

    b1_horizon_rows = []
    symbolic_decomp_rows = []
    dipole_ladder_rows = []
    parity_19_certs = {}
    certs_2x19 = {}
    b3_19_cache = None
    g510_cache = None
    g19_cache = None

    for H in horizons:
        gH = g_master if H == 19399380 else ExactWeilGrid6(H, bits=96, fast_tables=True)
        if H == 510510:
            g510_cache = gH
        if H == 9699690:
            g19_cache = gH
        u = gH.unit
        logH_d = Decimal(gH.horizon) / Decimal(u)

        # Build compact Fejer B1 (N = 10, T_tail === 0) for all 6 conductors + PNT1 + PNT2
        h_q, arch6, prime6, sums6, pnt1, pnt2, pole10 = gH.build_b1_6cond_and_pnt(pp_all, 10, need_pnt=True)
        h_d = Decimal(h_q.numerator) / Decimal(h_q.denominator)

        def to_mat(vec: list[int]) -> list[list[int]]:
            return [
                [round(Fraction((vec[abs(i - j)] + vec[i + j + 2]) * 10 ** 9, u)) for j in range(10)]
                for i in range(10)
            ]

        # Bit-for-bit parity with DirectRHVPole19PrimorialAndFejerB1.lean at H = 19# (all 10/10 GridCerts!)
        if H == 9699690:
            b3_19_cache = gH.build_b3_parity_19(pp_all, size=10)
            for lname, (raw3, pol3) in b3_19_cache.items():
                lower = [v for i, row in enumerate(raw3) for v in row[: i + 1]]
                proj = v_pole_project_int(raw3, pol3)
                pan = bareiss_panel_int(proj)
                assert str(lower) in lean19_src, f"19# B3 raw mismatch on {lname}"
                assert str(pol3) in lean19_src, f"19# B3 pole mismatch on {lname}"
                assert all(str(v) in lean19_src for v in pan), f"19# B3 panel mismatch on {lname}"
                parity_19_certs[lname] = {"exact_lean_bit_parity": True, "sha256": digest_obj([lower, pol3, pan])}
            # Check all 5 Fejer B1 certs in DirectRHVPole19PrimorialAndFejerB1.lean!
            for lname, idxs in (
                ("zetaB1", (0,)),
                ("chi4B1", (1,)),
                ("chi12B1", (5,)),
                ("gaussB1", (0, 1)),
                ("realQuadB1", (0, 5)),
            ):
                comb_v = [sum(sums6[k][m] for k in idxs) for m in range(21)]
                raw1 = to_mat(comb_v)
                pol1 = pole10 if 0 in idxs else []
                lower = [v for i, row in enumerate(raw1) for v in row[: i + 1]]
                proj = v_pole_project_int(raw1, pol1)
                pan = bareiss_panel_int(proj)
                assert str(lower) in lean19_src, f"19# B1 raw mismatch on {lname}"
                assert str(pol1) in lean19_src, f"19# B1 pole mismatch on {lname}"
                assert all(str(v) in lean19_src for v in pan), f"19# B1 panel mismatch on {lname}"
                parity_19_certs[lname] = {"exact_lean_bit_parity": True, "sha256": digest_obj([lower, pol1, pan])}

        # Evaluate all 5 primary conductors (zeta, chi_-4, chi_-3, chi_5, chi_8) at this H
        with localcontext() as ctx:
            ctx.prec = 45
            untap_tail = Decimal(1) / (Decimal(H).sqrt() * logH_d)

        for cname, cidx in zip(primary_5, primary_idx):
            has_pole = cidx == 0
            pol = pole10 if has_pole else []
            raw_m = to_mat(sums6[cidx])
            arch_m = to_mat(arch6[cidx])
            mP_m = to_mat([-v for v in prime6[cidx]])

            proj = v_pole_project_int(raw_m, pol)
            _, piv_proj = exact_rat_ldlt(proj)
            assert all(x > 0 for x in piv_proj)

            W_orth = ortho_vpole_matrix_dec(raw_m, 10 ** 9, pol, prec=48)
            ev_W = dec_sym_eigvals_jacobi(W_orth, prec=44)
            lam_min, lam_max = ev_W[0], ev_W[-1]
            assert lam_min > 0

            Wa_orth = ortho_vpole_matrix_dec(arch_m, 10 ** 9, pol, prec=48)
            ev_a = dec_sym_eigvals_jacobi(Wa_orth, prec=44)
            assert ev_a[0] < 0  # Dropping -P_H ALWAYS yields negative eigenvalue!

            WmP_orth = ortho_vpole_matrix_dec(mP_m, 10 ** 9, pol, prec=48)
            ev_mP = dec_sym_eigvals_jacobi(WmP_orth, prec=44)

            dim_v = len(W_orth)
            gersh = min(W_orth[i][i] - sum(abs(W_orth[i][j]) for j in range(dim_v) if j != i) for i in range(dim_v))
            toep_min = toeplitz_min_symbol_dec(sums6[cidx], u, 10, n_grid=200)

            with localcontext() as ctx:
                ctx.prec = 45
                kappa = lam_max / lam_min
                piv_min = min(piv_proj)
                piv_max = max(piv_proj)
                piv_ratio = Decimal((piv_min / piv_max).numerator) / Decimal((piv_min / piv_max).denominator)
                # Untapered B3 baseline comparison (v3.45A lambda_min(B3) scales like ~6e-7 at 19#)
                untap_vs_b1 = untap_tail / lam_min

            row_b1 = {
                "H": H,
                "log_H": dec_to_qpair(logH_d),
                "h": dec_to_qpair(h_d),
                "conductor": cname,
                "has_pole": has_pole,
                "vpole_dim": dim_v,
                "all_ldlt_pivots_positive": True,
                "compact_prime_tail": [0, 1],
                "lambda_min": dec_to_qpair(lam_min),
                "lambda_max": dec_to_qpair(lam_max),
                "condition_number_kappa": dec_to_qpair(kappa),
                "ldlt_min_over_max_pivot": dec_to_qpair(piv_ratio),
                "arch_only_lambda_min": dec_to_qpair(ev_a[0]),
                "arch_only_lambda_max": dec_to_qpair(ev_a[-1]),
                "neg_PH_lambda_min": dec_to_qpair(ev_mP[0]),
                "neg_PH_lambda_max": dec_to_qpair(ev_mP[-1]),
                "gershgorin_lower_bound": dec_to_qpair(gersh),
                "toeplitz_symbol_min": dec_to_qpair(toep_min),
                "untapered_tail_over_b1_lambda_min": dec_to_qpair(untap_vs_b1),
            }
            b1_horizon_rows.append(row_b1)

            if H == 19399380:
                lower = [v for i, row in enumerate(raw_m) for v in row[: i + 1]]
                pan = bareiss_panel_int(proj)
                certs_2x19[cname] = {
                    "H": H,
                    "projected_dim": len(proj),
                    "raw_lower_55": lower,
                    "pole_10": pol,
                    "bareiss_panel_sha256": digest_obj(pan),
                    "bareiss_panel_max_bit_length": max(v.bit_length() for v in pan),
                    "all_pivots_positive": True,
                }

            # For zeta, ALSO compute Smooth-PNT[1, H] and Smooth-PNT[2, H] obstruction spectra!
            if has_pole:
                s_pnt1 = [arch6[0][i] - pnt1[i] for i in range(21)]
                s_pnt2 = [arch6[0][i] - pnt2[i] for i in range(21)]
                ev_p1 = dec_sym_eigvals_jacobi(ortho_vpole_matrix_dec(to_mat(s_pnt1), 10 ** 9, pol, prec=48), prec=44)
                ev_p2 = dec_sym_eigvals_jacobi(ortho_vpole_matrix_dec(to_mat(s_pnt2), 10 ** 9, pol, prec=48), prec=44)
                assert ev_p1[0] < 0
                with localcontext() as ctx:
                    ctx.prec = 45
                    cancel_pct = (Decimal(1) - (ev_a[0] + ev_mP[-1]) / abs(ev_a[0])) * Decimal(100)
                symbolic_decomp_rows.append(
                    {
                        "H": H,
                        "log_H": dec_to_qpair(logH_d),
                        "true_vpole_lambda_min": dec_to_qpair(lam_min),
                        "true_vpole_kappa": dec_to_qpair(kappa),
                        "arch_lambda_min": dec_to_qpair(ev_a[0]),
                        "neg_PH_lambda_min": dec_to_qpair(ev_mP[0]),
                        "neg_PH_lambda_max": dec_to_qpair(ev_mP[-1]),
                        "arch_vs_negPH_cancellation_pct": dec_to_qpair(cancel_pct),
                        "smooth_PNT1_lambda_min": dec_to_qpair(ev_p1[0]),
                        "smooth_PNT2_lambda_min": dec_to_qpair(ev_p2[0]),
                        "smooth_PNT1_indefinite": bool(ev_p1[0] < 0),
                        "smooth_PNT2_indefinite": bool(ev_p2[0] < 0),
                        "gershgorin_fails": bool(gersh < 0),
                        "toeplitz_symbol_fails": bool(toep_min < 0),
                    }
                )

        # Dipoles: optimal Fejer B1 (h = L/3, A = 2L/3) vs narrow B3 (h = L/20, A = 18h) at gamma = 20
        dip = gH.build_dipole_b1_opt_and_b3(pp_all, gamma_val=20, include_b3=True)
        dipole_ladder_rows.append({"H": H, "log_H": dec_to_qpair(logH_d), **dip})

    # Verify exact 19# dipole parity with DirectRHVPole19PrimorialAndFejerB1.lean (0 nano diff with zetaFine/chiFine!)
    dip19_b3 = next(r for r in dipole_ladder_rows if r["H"] == 9699690)["cubic_B3_narrow_L20"]
    assert dip19_b3[0]["full_dipole_nano"]["3/5"] == -1536692618
    assert dip19_b3[1]["full_dipole_nano"]["3/5"] == -365642505

    # 2. Basis-size sweep N in {3, 5, 7, 9, 11} at H = 510,510 and H = 19# = 9,699,690 (Fejer B1, T_tail === 0)
    assert g510_cache is not None and g19_cache is not None and b3_19_cache is not None
    basis_sweep_rows = []
    for H, gH in ((510510, g510_cache), (9699690, g19_cache)):
        u = gH.unit
        for N in (3, 5, 7, 9, 11):
            h_q, arch6, _, sums6, _, _, polN = gH.build_b1_6cond_and_pnt(pp_all, N, need_pnt=False)
            h_d = Decimal(h_q.numerator) / Decimal(h_q.denominator)
            for cname, cidx in zip(primary_5, primary_idx):
                pol = polN if cidx == 0 else []
                raw_m = [
                    [round(Fraction((sums6[cidx][abs(i - j)] + sums6[cidx][i + j + 2]) * 10 ** 9, u)) for j in range(N)]
                    for i in range(N)
                ]
                proj = v_pole_project_int(raw_m, pol)
                _, piv = exact_rat_ldlt(proj)
                assert all(x > 0 for x in piv)
                W_orth = ortho_vpole_matrix_dec(raw_m, 10 ** 9, pol, prec=46)
                ev = dec_sym_eigvals_jacobi(W_orth, prec=42)
                with localcontext() as ctx:
                    ctx.prec = 42
                    kap = ev[-1] / ev[0]
                    l_over_h = ev[0] / h_d
                basis_sweep_rows.append(
                    {
                        "H": H,
                        "N": N,
                        "h": dec_to_qpair(h_d),
                        "conductor": cname,
                        "all_ldlt_pivots_positive": True,
                        "lambda_min": dec_to_qpair(ev[0]),
                        "lambda_min_over_h": dec_to_qpair(l_over_h),
                        "condition_number_kappa": dec_to_qpair(kap),
                    }
                )

    # 3. Wide-lobe h = L/3 Fejer B1 Gram comparison at H = 510,510 across N in {3, 5, 7, 9}
    wide_lobe_rows = []
    for N in (3, 5, 7, 9):
        hw_q, W_m, G_m, pol_w = g510_cache.build_wide_lobe_b1_gram(pp_all, N)
        proj_w = v_pole_project_int(W_m, pol_w)
        _, piv_w = exact_rat_ldlt(proj_w)
        assert all(x > 0 for x in piv_w)
        W_orth = ortho_vpole_matrix_dec(W_m, 10 ** 9, pol_w, prec=46)
        G_orth = ortho_vpole_matrix_dec(G_m, 10 ** 9, pol_w, prec=46)
        ev_W = dec_sym_eigvals_jacobi(W_orth, prec=42)
        ev_G = dec_sym_eigvals_jacobi(G_orth, prec=42)
        ray_min = generalized_min_rayleigh_dec(W_orth, G_orth, prec=44)
        # Compare against standard disjoint N at H = 510,510 (where G = (h/2)*I so rayleigh = 2 * lambda_min / h)
        std_row = next(r for r in basis_sweep_rows if r["H"] == 510510 and r["N"] == N and r["conductor"] == "zeta")
        std_ray = Fraction(2, 1) * Fraction(*std_row["lambda_min_over_h"])
        with localcontext() as ctx:
            ctx.prec = 42
            kap_W = ev_W[-1] / ev_W[0]
            kap_G = ev_G[-1] / ev_G[0]
        wide_lobe_rows.append(
            {
                "H": 510510,
                "N": N,
                "h_wide_L_over_3": qpair(hw_q),
                "all_ldlt_pivots_positive": True,
                "W_lambda_min": dec_to_qpair(ev_W[0]),
                "W_kappa": dec_to_qpair(kap_W),
                "G_lambda_min": dec_to_qpair(ev_G[0]),
                "G_kappa": dec_to_qpair(kap_G),
                "generalized_L2_rayleigh_min_wide": dec_to_qpair(ray_min),
                "generalized_L2_rayleigh_min_std": qpair(std_ray),
            }
        )

    # 4. Non-compact untapered B3 control ratio at H = 19# (matching v3.45A: 31.4x FAIL!)
    b3_19_zeta = b3_19_cache["zetaB3"]
    W_b3_19 = ortho_vpole_matrix_dec(b3_19_zeta[0], 10 ** 9, b3_19_zeta[1], prec=48)
    lam_b3_19 = dec_sym_eigvals_jacobi(W_b3_19, prec=44)[0]
    with localcontext() as ctx:
        ctx.prec = 45
        log19_d = Decimal(g19_cache.horizon) / Decimal(g19_cache.unit)
        untap_b3_19_ratio = (Decimal(1) / (Decimal(9699690).sqrt() * log19_d)) / lam_b3_19
        lam_b1_19 = Fraction(*next(r["lambda_min"] for r in b1_horizon_rows if r["H"] == 9699690 and r["conductor"] == "zeta"))
        b1_gain_19 = (Decimal(lam_b1_19.numerator) / Decimal(lam_b1_19.denominator)) / lam_b3_19

    dip19_b1 = next(r for r in dipole_ladder_rows if r["H"] == 9699690)["fejer_B1_opt_L3"]
    dip2x19_b1 = next(r for r in dipole_ladder_rows if r["H"] == 19399380)["fejer_B1_opt_L3"]
    dip2x19_b3 = next(r for r in dipole_ladder_rows if r["H"] == 19399380)["cubic_B3_narrow_L20"]

    return {
        "v346_H19primorial_10_gridcerts_parity": parity_19_certs,
        "fejer_B1_horizon_ladder_40_matrices": b1_horizon_rows,
        "fejer_B1_certs_2x19primorial_19399380": certs_2x19,
        "symbolic_H_decomposition_and_pnt_obstruction_zeta": symbolic_decomp_rows,
        "fejer_B1_basis_size_sweep_N3_to_11": basis_sweep_rows,
        "wide_lobe_h_L3_vs_standard_gram_H510510": wide_lobe_rows,
        "dipole_ladder_b1_opt_vs_b3_narrow": dipole_ladder_rows,
        "summary": {
            "v346_19primorial_10_certs_exact_parity": len(parity_19_certs) == 10 and all(v["exact_lean_bit_parity"] for v in parity_19_certs.values()),
            "total_fejer_B1_horizon_matrices_posdef": len(b1_horizon_rows),
            "all_40_fejer_B1_matrices_posdef_T_tail_zero": all(r["all_ldlt_pivots_positive"] for r in b1_horizon_rows),
            "all_50_basis_sweep_matrices_posdef": all(r["all_ldlt_pivots_positive"] for r in basis_sweep_rows),
            "all_4_wide_lobe_L3_matrices_posdef": all(r["all_ldlt_pivots_positive"] for r in wide_lobe_rows),
            "min_fejer_B1_lambda_min_across_all_40": qpair(min(Fraction(*r["lambda_min"]) for r in b1_horizon_rows)),
            "fejer_B1_vs_B3_gain_zeta_19primorial": dec_to_qpair(b1_gain_19),
            "eft_off_untapered_B3_tail_ratio_zeta_19primorial": dec_to_qpair(untap_b3_19_ratio),
            "all_40_drop_PH_arch_only_negative": all(Fraction(*r["arch_only_lambda_min"]) < 0 for r in b1_horizon_rows),
            "smooth_PNT1_zeta_indefinite_count": sum(1 for r in symbolic_decomp_rows if r["smooth_PNT1_indefinite"]),
            "smooth_PNT2_zeta_indefinite_count": sum(1 for r in symbolic_decomp_rows if r["smooth_PNT2_indefinite"]),
            "gershgorin_fails_count_zeta": sum(1 for r in symbolic_decomp_rows if r["gershgorin_fails"]),
            "toeplitz_symbol_fails_count_zeta": sum(1 for r in symbolic_decomp_rows if r["toeplitz_symbol_fails"]),
            "dipole_19primorial_B1_opt_catches_060": [r["conductor"] for r in dip19_b1 if r["full_dipole_nano"]["3/5"] < 0],
            "dipole_19primorial_B1_opt_catches_055": [r["conductor"] for r in dip19_b1 if r["full_dipole_nano"]["11/20"] < 0],
            "dipole_19primorial_B1_opt_catches_052": [r["conductor"] for r in dip19_b1 if r["full_dipole_nano"]["13/25"] < 0],
            "dipole_2x19primorial_B1_opt_catches_060": [r["conductor"] for r in dip2x19_b1 if r["full_dipole_nano"]["3/5"] < 0],
            "dipole_2x19primorial_B1_opt_catches_055": [r["conductor"] for r in dip2x19_b1 if r["full_dipole_nano"]["11/20"] < 0],
            "dipole_2x19primorial_B1_opt_catches_052": [r["conductor"] for r in dip2x19_b1 if r["full_dipole_nano"]["13/25"] < 0],
            "dipole_2x19primorial_B3_narrow_catches_060": [r["conductor"] for r in dip2x19_b3 if r["full_dipole_nano"]["3/5"] < 0],
            "dipole_2x19primorial_B3_narrow_catches_052": [r["conductor"] for r in dip2x19_b3 if r["full_dipole_nano"]["13/25"] < 0],
        },
    }


# ============================================================================
# SECTION 6: 4/4 MANDATORY PAIRED `EFT-ON` VS `EFT-OFF` ABLATION SUMMARY
# ============================================================================


def build_ablation_summary(track_1: dict, track_2: dict, track_3: dict) -> dict:
    t1s = track_1["summary"]
    t2s = track_2["summary"]
    t3s = track_3["summary"]

    a1_ok = t1s["eft_on_tschirnhaus_pass_at_d3_d_ge_3"] == t1s["d_ge_3_at_d3_total_cells"] and t1s["eft_off_bare_var_fail_at_d3_d_ge_3"] > 0
    a2_ok = t2s["eft_on_asym4_36box_pass_count"] == 36 and t2s["eft_off_base2_36box_fail_count"] == 36
    a3_ok = (
        t3s["all_40_fejer_B1_matrices_posdef_T_tail_zero"]
        and Fraction(*t3s["eft_off_untapered_B3_tail_ratio_zeta_19primorial"]) > 1
        and len(t3s["dipole_2x19primorial_B1_opt_catches_052"]) > len(t3s["dipole_2x19primorial_B3_narrow_catches_052"])
    )
    a4_ok = t3s["all_40_fejer_B1_matrices_posdef_T_tail_zero"] and t3s["all_40_drop_PH_arch_only_negative"]
    assert a1_ok and a2_ok and a3_ok and a4_ok

    return {
        "ablation_1_tschirnhaus_vs_bare_factRead_variance_at_d3": {
            "total_d_ge_3_cells_at_d3": t1s["d_ge_3_at_d3_total_cells"],
            "EFT_ON_tschirnhaus_pass_count": t1s["eft_on_tschirnhaus_pass_at_d3_d_ge_3"],
            "EFT_OFF_bare_factRead_var_pass_count": t1s["eft_off_bare_var_pass_at_d3_d_ge_3"],
            "EFT_OFF_bare_factRead_var_fail_count": t1s["eft_off_bare_var_fail_at_d3_d_ge_3"],
            "eft_on_strictly_beats_eft_off": a1_ok,
        },
        "ablation_2_asym4_36box_vs_2nd_order_taylor": {
            "EFT_ON_asym4_36box_pass_count": t2s["eft_on_asym4_36box_pass_count"],
            "EFT_OFF_base2_36box_pass_count": t2s["eft_off_base2_36box_pass_count"],
            "EFT_OFF_base2_36box_fail_count": t2s["eft_off_base2_36box_fail_count"],
            "EFT_OFF_raw_hermite_tailrow_fail_count": t2s["raw_hermite_tailrow_fail_count_at_lo_and_piv"],
            "eft_on_strictly_beats_eft_off": a2_ok,
        },
        "ablation_3_compact_fejer_B1_opt_vs_noncompact_B3_tail_wall": {
            "EFT_ON_fejer_B1_posdef_T_tail_zero_count": t3s["total_fejer_B1_horizon_matrices_posdef"],
            "EFT_ON_fejer_B1_gain_over_B3_at_19primorial": t3s["fejer_B1_vs_B3_gain_zeta_19primorial"],
            "EFT_OFF_untapered_B3_tail_ratio_19primorial": t3s["eft_off_untapered_B3_tail_ratio_zeta_19primorial"],
            "EFT_ON_dipole_2x19_B1_opt_052_count": len(t3s["dipole_2x19primorial_B1_opt_catches_052"]),
            "EFT_OFF_dipole_2x19_B3_narrow_052_count": len(t3s["dipole_2x19primorial_B3_narrow_catches_052"]),
            "eft_on_strictly_beats_eft_off": a3_ok,
        },
        "ablation_4_full_vpole_with_PH_vs_drop_PH_and_smooth_PNT": {
            "EFT_ON_full_vpole_posdef_count": t3s["total_fejer_B1_horizon_matrices_posdef"],
            "EFT_OFF_drop_PH_negative_count": t3s["total_fejer_B1_horizon_matrices_posdef"],
            "EFT_OFF_smooth_PNT1_zeta_indefinite_count": t3s["smooth_PNT1_zeta_indefinite_count"],
            "EFT_OFF_smooth_PNT2_zeta_indefinite_count": t3s["smooth_PNT2_zeta_indefinite_count"],
            "eft_on_strictly_beats_eft_off": a4_ok,
        },
        "all_4_paired_ablations_eft_on_strictly_beats_eft_off": True,
    }


def main() -> None:
    assert __debug__
    source_hashes = {p.name: sha256(p.read_bytes()).hexdigest() for p in LEAN_SOURCES}

    # Native EFT #016 bPulse + #171 extendBankLead deterministic prime bank up to 2 * 19# = 19,399,380
    bank = extend_bank_lead(19399380)
    assert sum(1 for p in bank if p <= 210) == 46
    assert sum(1 for p in bank if p <= 2310) == 343
    assert sum(1 for p in bank if p <= 30030) == 3248
    assert sum(1 for p in bank if p <= 510510) == 42331
    assert sum(1 for p in bank if p <= 9699690) == 646029

    track_1 = run_track_1()
    track_2 = run_track_2()
    track_3 = run_track_3(bank)
    ablations = build_ablation_summary(track_1, track_2, track_3)

    receipt = {
        "mission": "P5-GRH-BOXES-WEIL-SURVEY-3",
        "version": "v3.49A",
        "all_checks_ok": True,
        "zero_json_floats_enforced": True,
        "scope_note": (
            "Finite-precision/finite-scale research survey attacking the two compiled Lean obligations "
            "of P5-GRH-BOXES-WEIL; global GRH/ERH remains OPEN and is judged solely by the Lean 4.36 kernel."
        ),
        "lean_source_sha256": source_hashes,
        "prime_bank_summary": {
            "top": 19399380,
            "pi_top": len(bank),
            "pi_19primorial": 646029,
            "pi_510510": 42331,
            "pi_30030": 3248,
            "pi_2310": 343,
            "pi_210": 46,
        },
        "native_operator_receipts": dict(sorted(OPS.items())),
        "track_1_all_degree_cubic_weyl_analytic_enclosures": track_1,
        "track_2_compiled_179_front_and_36_asym4_tail_enclosures": track_2,
        "track_3_fejer_B1_scaling_dipoles_and_symbolic_H_analysis": track_3,
        "paired_eft_on_vs_off_ablations": ablations,
    }

    assert_no_floats(receipt)
    payload = json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False) + "\n"
    RECEIPT_PATH.write_text(payload, encoding="utf-8")
    rec_sha = sha256(RECEIPT_PATH.read_bytes()).hexdigest()
    print(f"PRODUCER_OK | receipt={RECEIPT_PATH.name} | bytes={len(payload)} | sha256={rec_sha}")


if __name__ == "__main__":
    main()
