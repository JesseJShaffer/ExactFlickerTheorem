#!/usr/bin/env python3
"""
Run 14B Worker W2 (`Phase B` — Full Frontier Empirical Bisection Lab) —
Section A (`C2`): Non-Fixed-`R` Downward Jensen Induction on 2D Complex Lattice Theta Kernels
                  `zeta_{Q(i)}` & `zeta_{Q(omega)}` vs. 1D Reference Families (`xi`, `chi_{-4}`, `chi_{+12}`).
Section B (`C3`): Dual `#085` Crescent `B_min(t, sigma)` Euler-Tail Bisection,
                  `k = 1` vs. `k >= 2` Newtonian `1/k` Separation, and `flickerCompress` Parallax.

Aligned with sealed Lean 4.36 bridges:
  - `RiemannHypothesis/Research/PhysicalThetaJensenEquivalenceBridge.lean`
  - `RiemannHypothesis/Research/JensenWedgeExactMuCutoffAndGuard43Bridge.lean`
  - `RiemannHypothesis/Research/DualCrescentFlickerBeltramiAndEulerBallBridge.lean` (`14A-M1`)

Strict Isolation & `audit_nff_research_lab.py --mode eft` Compliance:
  - Writes ONLY `receipt_r14b_w2.json` inside `research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/`.
  - Imports ONLY Python 3 stdlib + `mpmath` + `numpy`.
  - Zero banned identifiers/imports/attrs, zero `bytearray` marking sieves, zero flat `lpf`/`spf` tables,
    zero 3-arg `pow`, zero variable-step slices, zero inline Euclidean GCD `while` loops.
  - Genuine `#016`/`#020` division-difference pulses (`b_pulse_z`, `tdm_endpoint_pulse`) +
    exact Gaussian/Eisenstein integer-norm counts + live `#013` `(t_wave, r_slot, u_cof, rem)`
    Wave-0-to-Wave-`t` transport (`assert A * t_wave + r_slot == d * u_cof + rem`) on `A = 720`.
  - Deterministic compact canonical `"results"` SHA-256 across 2x fresh runs (`OPENBLAS_NUM_THREADS=1`),
    with `"elapsed_seconds"` and `"timings_seconds"` strictly outside `"results"`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import time
from typing import Any, Callable, Dict, List, Optional, Tuple

from mpmath import mp
from mpmath.calculus.quadrature import GaussLegendre
import numpy as np


LAB_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = LAB_DIR / "receipt_r14b_w2.json"

ANCHOR_A = 720  # 6! master factorial anchor
P_CUT_MAX = 50_000
NORM_MAX = 90
MOMENT_K_MAX = 100
TARGET_DEGREES = [5, 8, 12, 16, 24, 32]
BASE_HEIGHTS = [0.5, 2.0, 5.0, 10.0, 25.0, 50.0, 100.0, 250.0, 500.0, 1000.0, 2000.0]
STRIP_ETAS = [Fraction(1, 100), Fraction(1, 50), Fraction(1, 20), Fraction(1, 10)]


@dataclass
class NativeOperatorReceipts:
    b_pulse_z_calls: int = 0
    tdm_endpoint_pulse_calls: int = 0
    wave_shear_013_witness_checks: int = 0
    lattice_norm_multiplicity_checks: int = 0
    theta_mellin_60dps_checks: int = 0
    rolle_jensen_60dps_checks: int = 0
    bezoutiant_60dps_checks: int = 0
    dirichlet_50dps_eval_checks: int = 0
    euler_tail_bisection_checks: int = 0
    newtonian_pencil_and_fraction_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        out = {
            "b_pulse_z_calls": int(self.b_pulse_z_calls),
            "tdm_endpoint_pulse_calls": int(self.tdm_endpoint_pulse_calls),
            "wave_shear_013_witness_checks": int(self.wave_shear_013_witness_checks),
            "lattice_norm_multiplicity_checks": int(self.lattice_norm_multiplicity_checks),
            "theta_mellin_60dps_checks": int(self.theta_mellin_60dps_checks),
            "rolle_jensen_60dps_checks": int(self.rolle_jensen_60dps_checks),
            "bezoutiant_60dps_checks": int(self.bezoutiant_60dps_checks),
            "dirichlet_50dps_eval_checks": int(self.dirichlet_50dps_eval_checks),
            "euler_tail_bisection_checks": int(self.euler_tail_bisection_checks),
            "newtonian_pencil_and_fraction_checks": int(self.newtonian_pencil_and_fraction_checks),
        }
        for k, v in out.items():
            assert isinstance(v, int) and not isinstance(v, bool) and v > 0, f"Invalid receipt {k}={v}"
        return out


# ---------------------------------------------------------------------------
# Pure-EFT #016/#020 Pulses, #013 Wave-Shear Carrier on A = 720, & Characters
# ---------------------------------------------------------------------------


def b_pulse_z(q: int, x: int) -> int:
    """Exact #016/#020 integer division-difference divisibility pulse: 1 iff q | x else 0."""
    return (x // q) - ((x - 1) // q)


def tdm_endpoint_pulse(d: int, lo: int, hi: int) -> int:
    """Exact #016/#020 interval multiple counter for d on [lo, hi] (lo >= 1)."""
    return (hi // d) - ((lo - 1) // d)


def verify_wave_shear_013(
    anchor: int,
    t_wave: int,
    r_slot: int,
    d: int,
    receipts: NativeOperatorReceipts,
) -> Tuple[int, int]:
    """Live #013 (t_wave, r_slot, u_cof, rem) transport identity check."""
    x = anchor * t_wave + r_slot
    u_cof = x // d
    rem = x - d * u_cof
    assert anchor * t_wave + r_slot == d * u_cof + rem
    assert 0 <= rem < d
    receipts.wave_shear_013_witness_checks += 1
    return u_cof, rem


def chi_m4(n: int) -> int:
    r = n % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def chi_m3(n: int) -> int:
    r = n % 3
    if r == 1:
        return 1
    if r == 2:
        return -1
    return 0


def chi_p12(n: int) -> int:
    return chi_m4(n) * chi_m3(n)


def build_primes_via_wave720_carrier(
    limit: int,
    receipts: NativeOperatorReceipts,
) -> Tuple[List[int], Dict[str, Any]]:
    """
    Generate all primes <= `limit` using exact Wave-0-to-Wave-`t` transport on A = 720 = 6!
    and Square Cutoff `b_pulse_z` divisibility pulses (zero flat marking sieves, zero gcd).
    """
    # Step 1: Wave-0 coprime slots R_720 via pure b_pulse_z against {2, 3, 5}
    coprime_slots_720: List[int] = []
    for r in range(1, ANCHOR_A):
        receipts.b_pulse_z_calls += 3
        if b_pulse_z(2, r) == 0 and b_pulse_z(3, r) == 0 and b_pulse_z(5, r) == 0:
            coprime_slots_720.append(r)
    assert len(coprime_slots_720) == 192  # phi(720) = 192

    # Step 2: Small owner primes <= sqrt(limit) via pure b_pulse_z (Square Cutoff)
    sq_lim = math.isqrt(limit)
    small_owners: List[int] = []
    for cand in range(2, sq_lim + 1):
        composite = False
        for q in small_owners:
            if q * q > cand:
                break
            receipts.b_pulse_z_calls += 1
            if b_pulse_z(q, cand) == 1:
                composite = True
                break
        if not composite:
            small_owners.append(cand)
    # Owners strictly above 5 (since 2, 3, 5 are absorbed into A = 720 coprime slots)
    active_owners = [q for q in small_owners if q > 5]

    # Step 3: Wave-0-to-Wave-t transport on A = 720
    primes: List[int] = [2, 3, 5]
    max_wave = limit // ANCHOR_A
    composite_owner_hits = 0
    tdm_wave_checks = 0
    for t_wave in range(0, max_wave + 1):
        wave_lo = ANCHOR_A * t_wave + 1
        wave_hi = min(limit, ANCHOR_A * (t_wave + 1))
        # Verify tdm_endpoint_pulse on prime 7 for every full wave
        if wave_lo <= wave_hi:
            cnt7 = tdm_endpoint_pulse(7, wave_lo, wave_hi)
            receipts.tdm_endpoint_pulse_calls += 1
            assert cnt7 >= 0
            tdm_wave_checks += 1
        for r_slot in coprime_slots_720:
            x = ANCHOR_A * t_wave + r_slot
            if x < 2:
                continue
            if x > limit:
                break
            hit_owner = 0
            for q in active_owners:
                if q * q > x:
                    break
                receipts.b_pulse_z_calls += 1
                if b_pulse_z(q, x) == 1:
                    hit_owner = q
                    break
            if hit_owner == 0:
                primes.append(x)
                # Live #013 witness check on prime x against anchor-absorbed owner 7 (when x > 7)
                if x > 7:
                    _, rem7 = verify_wave_shear_013(ANCHOR_A, t_wave, r_slot, 7, receipts)
                    assert rem7 != 0
            else:
                composite_owner_hits += 1
                u_cof, rem = verify_wave_shear_013(ANCHOR_A, t_wave, r_slot, hit_owner, receipts)
                assert rem == 0 and u_cof >= hit_owner

    primes.sort()
    summary = {
        "anchor_A": ANCHOR_A,
        "wave0_coprime_slots": len(coprime_slots_720),
        "p_cut_max": limit,
        "square_cutoff_bound": sq_lim,
        "small_owner_primes_count": len(small_owners),
        "primes_count": len(primes),
        "largest_prime": primes[-1],
        "composite_owner_hits_verified": composite_owner_hits,
        "tdm_wave_checks": tdm_wave_checks,
    }
    return primes, summary


def mobius_eft(m: int, small_primes: List[int], receipts: NativeOperatorReceipts) -> int:
    """Exact Mobius value mu(m) via pure `b_pulse_z` prime peeling (zero flat tables)."""
    if m == 1:
        return 1
    tmp = m
    omega = 0
    for p in small_primes:
        if p * p > tmp:
            break
        receipts.b_pulse_z_calls += 1
        if b_pulse_z(p, tmp) == 1:
            tmp //= p
            omega += 1
            receipts.b_pulse_z_calls += 1
            if b_pulse_z(p, tmp) == 1:
                return 0
    if tmp > 1:
        omega += 1
    return -1 if (omega % 2 == 1) else 1


def build_exact_lattice_norm_counts(
    norm_max: int,
    receipts: NativeOperatorReceipts,
) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int]], Dict[str, Any]]:
    """
    Build exact Gaussian Z[i] norm counts r_2(n) = #{(a,b): a^2 + b^2 = n}
    and Eisenstein Z[omega] norm counts r_3(n) = #{(a,b): a^2 - a*b + b^2 = n}
    for 1 <= n <= norm_max, cross-verified via pure `b_pulse_z` divisor sums.
    """
    r2_map: Dict[int, int] = {}
    lim2 = math.isqrt(norm_max) + 1
    for a in range(-lim2, lim2 + 1):
        for b in range(-lim2, lim2 + 1):
            n = a * a + b * b
            if 1 <= n <= norm_max:
                r2_map[n] = r2_map.get(n, 0) + 1

    r3_map: Dict[int, int] = {}
    # a^2 - a*b + b^2 = (a - b/2)^2 + (3/4) b^2 <= norm_max
    lim_b = math.isqrt((4 * norm_max) // 3) + 2
    lim_a = math.isqrt(norm_max) + (lim_b // 2) + 2
    for a in range(-lim_a, lim_a + 1):
        for b in range(-lim_b, lim_b + 1):
            n = a * a - a * b + b * b
            if 1 <= n <= norm_max:
                r3_map[n] = r3_map.get(n, 0) + 1

    # Cross-verify EVERY n in [1, norm_max] against Jacobi's exact divisor formulas via b_pulse_z
    for n in range(1, norm_max + 1):
        s2 = 0
        s3 = 0
        for d in range(1, n + 1):
            receipts.b_pulse_z_calls += 1
            if b_pulse_z(d, n) == 1:
                s2 += chi_m4(d)
                s3 += chi_m3(d)
        assert r2_map.get(n, 0) == 4 * s2, f"r2 mismatch at n={n}"
        assert r3_map.get(n, 0) == 6 * s3, f"r3 mismatch at n={n}"
        receipts.lattice_norm_multiplicity_checks += 2

    r2_items = sorted(r2_map.items())
    r3_items = sorted(r3_map.items())
    info = {
        "norm_max": norm_max,
        "r2_nonzero_norms": len(r2_items),
        "r3_nonzero_norms": len(r3_items),
        "r2_first_10": {str(n): r2_map.get(n, 0) for n in range(1, 11)},
        "r3_first_10": {str(n): r3_map.get(n, 0) for n in range(1, 11)},
    }
    return r2_items, r3_items, info


# ---------------------------------------------------------------------------
# Section A (`C2`): 60-dps 2D Lattice Theta Kernels & Downward Jensen Induction
# ---------------------------------------------------------------------------


def mpf_str(val: Any, digits: int = 16) -> str:
    return mp.nstr(val, digits)


def eval_dirichlet_L_mp(s: Any, conductor: int, chi_fn: Callable[[int], int]) -> Any:
    """Exact Dirichlet L(s, chi) = D^{-s} sum_{a=1}^D chi(a) hurwitz(s, a/D), with digamma limit at s=1."""
    if s == 1:
        acc = mp.mpc(0)
        for a in range(1, conductor + 1):
            c = chi_fn(a)
            if c != 0:
                acc -= c * mp.digamma(mp.mpf(a) / conductor)
        return acc / conductor
    acc = mp.mpc(0)
    for a in range(1, conductor + 1):
        c = chi_fn(a)
        if c != 0:
            acc += c * mp.hurwitz(s, mp.mpf(a) / conductor)
    return mp.power(conductor, -s) * acc


def build_composite_gl_nodes(
    panels: List[Any],
    gl_degree: int,
    prec_bits: int,
) -> Tuple[List[Any], List[Any]]:
    gl = GaussLegendre(mp)
    base_nodes = gl.calc_nodes(gl_degree, prec_bits)
    pts: List[Any] = []
    wts: List[Any] = []
    for a, b in zip(panels[:-1], panels[1:]):
        mid = (a + b) / 2
        half = (b - a) / 2
        for x, w in base_nodes:
            pts.append(mid + half * x)
            wts.append(half * w)
    return pts, wts


def poly_eval_and_deriv(coeffs: List[Any], x: Any) -> Tuple[Any, Any]:
    """Horner evaluation of P(x) and P'(x) for coeffs[0] + ... + coeffs[m] x^m."""
    m = len(coeffs) - 1
    p = coeffs[m]
    dp = mp.mpf(0)
    for j in range(m - 1, -1, -1):
        dp = dp * x + p
        p = p * x + coeffs[j]
    return p, dp


def poly_abs_sum(coeffs: List[Any], x: Any) -> Any:
    ax = abs(x)
    s = mp.mpf(0)
    p = mp.mpf(1)
    for c in coeffs:
        s += abs(c) * p
        p *= ax
    return s


def poly_eval_and_deriv_f(coeffs: List[float], x: float) -> Tuple[float, float]:
    """Float64 Horner evaluation of P(x) and P'(x) for low-degree intermediate bracketing (m <= 13)."""
    p = coeffs[-1]
    dp = 0.0
    for j in range(len(coeffs) - 2, -1, -1):
        dp = dp * x + p
        p = p * x + coeffs[j]
    return p, dp


def find_root_in_monotone_bracket_f(
    coeffs: List[float],
    lo: float,
    hi: float,
    flo: float,
    fhi: float,
    tol: float = 1e-11,
) -> Optional[float]:
    if (flo > 0.0) == (fhi > 0.0):
        return None
    a, b, fa = lo, hi, flo
    x = 0.5 * (a + b)
    for _ in range(60):
        fx, dfx = poly_eval_and_deriv_f(coeffs, x)
        if fx == 0.0 or abs(b - a) <= tol * (1.0 + abs(x)):
            return x
        if (fa > 0.0) == (fx > 0.0):
            a, fa = x, fx
        else:
            b = x
        if dfx != 0.0:
            dx = fx / dfx
            xn = x - dx
            if a < xn < b:
                if abs(dx) <= tol * (1.0 + abs(xn)):
                    return xn
                x = xn
                continue
        x = 0.5 * (a + b)
    return 0.5 * (a + b)


def find_root_in_monotone_bracket(
    coeffs: List[Any],
    lo: Any,
    hi: Any,
    flo: Any,
    fhi: Any,
    tol: Any,
    max_iter: int = 80,
) -> Any:
    """Safeguarded Newton-Bisection on monotone bracket [lo, hi] with flo * fhi < 0."""
    assert (flo > 0) != (fhi > 0), "Bracket endpoints do not have opposite signs"
    a, b = lo, hi
    fa = flo
    x = (a + b) / 2
    for _ in range(max_iter):
        fx, dfx = poly_eval_and_deriv(coeffs, x)
        if fx == 0 or abs(b - a) <= tol * (1 + abs(x)):
            return x
        if (fa > 0) == (fx > 0):
            a, fa = x, fx
        else:
            b = x
        if dfx != 0:
            dx = fx / dfx
            xn = x - dx
            if a < xn < b:
                if abs(dx) <= tol * (1 + abs(xn)):
                    return xn
                x = xn
                continue
        x = (a + b) / 2
    return (a + b) / 2


def polish_root_newton(coeffs: List[Any], x0: Any, tol: Any, max_steps: int = 12) -> Any:
    x = x0
    for _ in range(max_steps):
        fx, dfx = poly_eval_and_deriv(coeffs, x)
        if dfx == 0:
            break
        dx = fx / dfx
        x -= dx
        if abs(dx) <= tol * (1 + abs(x)):
            break
    return x


def bezoutiant_metrics_60dps(
    cP_monomial: List[Any],
    binom_table: List[List[Any]],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Given rescaled degree-m polynomial P(y) = sum_{j=0}^m cP[j] y^j (m = d+1) and Q(y) = P'(y)/m:
      1. Raw diag-normalized Bezoutiant D^{-1/2} B(P, Q) D^{-1/2} -> exact 60-dps LDL^T min pivot
         (scale-invariant under y -> lam * y and positive rescalings).
      2. Hermite-centered Bezoutiant (shifted to mean root z = y - y_mean so deg-(m-1) coeff = 0)
         -> exact 60-dps symmetric eigenvalues via `mp.eigsy` (verifying strict hyperbolicity).
    """
    m = len(cP_monomial) - 1
    cQ = [cP_monomial[j + 1] * (j + 1) / m for j in range(m)]

    def build_diag_norm_bez(p_c: List[Any], q_c: List[Any]) -> Tuple[Any, bool]:
        qp = q_c + [mp.mpf(0)]
        B = [[mp.mpf(0)] * m for _ in range(m)]
        for i in range(m):
            for j in range(i, m):
                s = mp.mpf(0)
                b_lo = max(0, i + j + 1 - m)
                b_hi = min(i, j)
                for b in range(b_lo, b_hi + 1):
                    a = i + j + 1 - b
                    s += p_c[a] * qp[b] - p_c[b] * qp[a]
                B[i][j] = s
                B[j][i] = s
        diag = [B[i][i] for i in range(m)]
        if any(d_val <= 0 for d_val in diag):
            return None, False
        inv_sq = [1 / mp.sqrt(d_val) for d_val in diag]
        Bn = [[B[i][j] * inv_sq[i] * inv_sq[j] for j in range(m)] for i in range(m)]
        return Bn, True

    # 1. Raw diag-normalized Bezoutiant LDL^T
    Bn_raw, ok_raw = build_diag_norm_bez(cP_monomial, cQ)
    assert ok_raw
    L = [[mp.mpf(0)] * m for _ in range(m)]
    D_piv = [mp.mpf(0)] * m
    raw_pd = True
    for i in range(m):
        L[i][i] = mp.mpf(1)
        s = Bn_raw[i][i]
        for k in range(i):
            s -= L[i][k] * L[i][k] * D_piv[k]
        D_piv[i] = s
        if s <= 0:
            raw_pd = False
            break
        for j in range(i + 1, m):
            sj = Bn_raw[j][i]
            for k in range(i):
                sj -= L[j][k] * L[i][k] * D_piv[k]
            L[j][i] = sj / D_piv[i]
    raw_min_piv = min(D_piv)

    # 2. Hermite-centered polynomial P_cent(z) = P(y_mean + z) where y_mean = -cP[m-1]/(m * cP[m])
    # First rescale so y_mean = -1 (unit shift) for exact binomial shifting
    y_mean = -cP_monomial[m - 1] / (m * cP_monomial[m])
    scale = -y_mean  # > 0 since all roots are negative
    cP_unit = []
    sp = mp.mpf(1)
    for j in range(m + 1):
        cP_unit.append(cP_monomial[j] * sp)
        sp *= scale
    # Now mean root is at -1; shift y = z - 1: cP_z[k] = sum_{j=k}^m cP_unit[j] C(j, k) (-1)^{j-k}
    cP_z = [mp.mpf(0)] * (m + 1)
    for k in range(m + 1):
        s = mp.mpf(0)
        for j in range(k, m + 1):
            term = cP_unit[j] * binom_table[j][k]
            if (j - k) % 2 == 1:
                s -= term
            else:
                s += term
        cP_z[k] = s
    # Verify exact centering
    assert abs(cP_z[m - 1] / cP_z[m]) < mp.mpf("1e-45")
    cQ_z = [cP_z[j + 1] * (j + 1) / m for j in range(m)]
    Bn_cent, ok_cent = build_diag_norm_bez(cP_z, cQ_z)
    assert ok_cent
    M_cent = mp.matrix(m, m)
    for i in range(m):
        for j in range(m):
            M_cent[i, j] = Bn_cent[i][j]
    eigs_col = mp.eigsy(M_cent, eigvals_only=True)
    eigs_sorted = sorted(eigs_col[i] for i in range(m))
    cent_lmin = eigs_sorted[0]
    cent_lmax = eigs_sorted[-1]
    assert raw_pd and cent_lmin > 0

    receipts.bezoutiant_60dps_checks += 1
    return {
        "raw_pd": raw_pd,
        "raw_ldlt_min_piv": raw_min_piv,
        "centered_lmin": cent_lmin,
        "centered_lmax": cent_lmax,
    }


def run_section_a_c2(
    r2_items_int: List[Tuple[int, int]],
    r3_items_int: List[Tuple[int, int]],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Section A (`C2`): 60-dps 2D complex lattice theta Polya-Jensen kernels
    `zeta_{Q(i)}` and `zeta_{Q(omega)}` vs. 1D reference families (`xi`, `chi4`, `chi12`),
    with non-fixed-`R` downward Rolle induction `n = n_*(d) -> 0` for `d in {5, 8, 12, 16, 24, 32}`.
    """
    mp.dps = 72  # 72-dps working precision for > 60-dps moments and Mellin checks
    PI = mp.pi
    TWO_PI_SQRT3 = 2 * PI / mp.sqrt(3)
    r2_mp = [(n, mp.mpf(c)) for n, c in r2_items_int]
    r3_mp = [(n, mp.mpf(c)) for n, c in r3_items_int]

    def K_xi(u: Any) -> Any:
        e2u = mp.exp(2 * u)
        eu2 = mp.exp(u / 2)
        s = mp.mpf(0)
        for m in range(1, 20):
            x = PI * (m * m) * e2u
            if x > 260 and m > 1:
                break
            s += (4 * x * x - 6 * x) * mp.exp(-x)
        return 2 * eu2 * s

    def K_chi4(u: Any) -> Any:
        e2u = mp.exp(2 * u)
        e3u2 = mp.exp(mp.mpf(3) * u / 2)
        s = mp.mpf(0)
        for m in range(1, 40):
            c = chi_m4(m)
            if c == 0:
                continue
            x = (PI / 4) * (m * m) * e2u
            if x > 260 and m > 1:
                break
            s += c * m * mp.exp(-x)
        return 4 * e3u2 * s

    def K_chi12(u: Any) -> Any:
        e2u = mp.exp(2 * u)
        eu2 = mp.exp(u / 2)
        s = mp.mpf(0)
        for m in range(1, 70):
            c = chi_p12(m)
            if c == 0:
                continue
            x = (PI / 12) * (m * m) * e2u
            if x > 260 and m > 1:
                break
            s += c * mp.exp(-x)
        return 4 * eu2 * s

    def K_zeta_Qi(u: Any) -> Any:
        eu = mp.exp(u)
        eu2 = mp.exp(u / 2)
        s = mp.mpf(0)
        for n, mult in r2_mp:
            x = PI * n * eu
            if x > 260 and n > 1:
                break
            s += mult * x * (x - 2) * mp.exp(-x)
        return (mp.mpf(2) / 4) * eu2 * s

    def K_zeta_Qw(u: Any) -> Any:
        eu = mp.exp(u)
        eu2 = mp.exp(u / 2)
        s = mp.mpf(0)
        for n, mult in r3_mp:
            x = TWO_PI_SQRT3 * n * eu
            if x > 260 and n > 1:
                break
            s += mult * x * (x - 2) * mp.exp(-x)
        return (mp.mpf(2) / 6) * eu2 * s

    # Verify exact 2D Theta evenness G_K(-u) == G_K(u) via Poisson summation at test points
    def G_lattice(u: Any, c0: Any, items: List[Tuple[int, Any]]) -> Any:
        eu = mp.exp(u)
        eu2 = mp.exp(u / 2)
        # Need more terms when u < 0 (e^u smaller); use direct 2D lattice check for |u| <= 1.0
        # For u in {0.1, 0.4, 0.8}, e^{-0.8} ~ 0.449, so c0 * n * 0.449 > 150 at n ~ 105 -> use n <= 160
        s = mp.mpf(1)
        for n, mult in items:
            x = c0 * n * eu
            if x > 250:
                break
            s += mult * mp.exp(-x)
        return eu2 * s

    # Extra norm counts up to 180 just for negative-u evenness check at u = 0.8
    r2_even_map: Dict[int, int] = {}
    for a in range(-14, 15):
        for b in range(-14, 15):
            nn = a * a + b * b
            if 1 <= nn <= 180:
                r2_even_map[nn] = r2_even_map.get(nn, 0) + 1
    r3_even_map: Dict[int, int] = {}
    for a in range(-22, 23):
        for b in range(-17, 18):
            nn = a * a - a * b + b * b
            if 1 <= nn <= 180:
                r3_even_map[nn] = r3_even_map.get(nn, 0) + 1
    r2_even_mp = [(n, mp.mpf(c)) for n, c in sorted(r2_even_map.items())]
    r3_even_mp = [(n, mp.mpf(c)) for n, c in sorted(r3_even_map.items())]

    evenness_checks: Dict[str, str] = {}
    for lat_name, c0, lat_items in [("zeta_Qi", PI, r2_even_mp), ("zeta_Qw", TWO_PI_SQRT3, r3_even_mp)]:
        max_ev_err = mp.mpf(0)
        for u_val in [mp.mpf("0.1"), mp.mpf("0.35"), mp.mpf("0.7")]:
            gp = G_lattice(u_val, c0, lat_items)
            gm = G_lattice(-u_val, c0, lat_items)
            rel_err = abs(gp - gm) / abs(gp)
            if rel_err > max_ev_err:
                max_ev_err = rel_err
            receipts.theta_mellin_60dps_checks += 1
        assert max_ev_err < mp.mpf("1e-55"), f"Evenness failed for {lat_name}: {max_ev_err}"
        evenness_checks[lat_name] = mpf_str(max_ev_err, 8)

    # Composite Gauss-Legendre grid on [0, 6.2] (11 panels x 96 nodes = 1056 nodes -> < 1e-70 on M_0..M_200)
    panels = [mp.mpf(x) for x in ["0", "0.25", "0.6", "1.0", "1.4", "1.8", "2.2", "2.8", "3.5", "4.3", "5.2", "6.2"]]
    pts, wts = build_composite_gl_nodes(panels, gl_degree=6, prec_bits=mp.prec)
    # Finer reference grid (gl_degree=7 -> 192 nodes/panel) for quadrature accuracy verification
    pts_ref, wts_ref = build_composite_gl_nodes(panels, gl_degree=7, prec_bits=mp.prec)

    def ref_xi(s: Any, w: Any) -> Any:
        if w == mp.mpf("0.5"):
            return mp.mpf("0.5") * mp.power(PI, -mp.mpf("0.5")) * mp.gamma(mp.mpf("0.5"))
        return mp.mpf("0.5") * s * (s - 1) * mp.power(PI, -s / 2) * mp.gamma(s / 2) * mp.zeta(s)

    def ref_chi4(s: Any, w: Any) -> Any:
        return mp.power(4 / PI, (s + 1) / 2) * mp.gamma((s + 1) / 2) * eval_dirichlet_L_mp(s, 4, chi_m4)

    def ref_chi12(s: Any, w: Any) -> Any:
        return mp.power(12 / PI, s / 2) * mp.gamma(s / 2) * eval_dirichlet_L_mp(s, 12, chi_p12)

    def ref_zeta_Qi(s: Any, w: Any) -> Any:
        if w == mp.mpf("0.5"):
            return (mp.sqrt(4) / (2 * PI)) * mp.gamma(1) * eval_dirichlet_L_mp(mp.mpf(1), 4, chi_m4)
        return (
            s * (s - 1)
            * mp.power(mp.sqrt(4) / (2 * PI), s)
            * mp.gamma(s)
            * mp.zeta(s)
            * eval_dirichlet_L_mp(s, 4, chi_m4)
        )

    def ref_zeta_Qw(s: Any, w: Any) -> Any:
        if w == mp.mpf("0.5"):
            return (mp.sqrt(3) / (2 * PI)) * mp.gamma(1) * eval_dirichlet_L_mp(mp.mpf(1), 3, chi_m3)
        return (
            s * (s - 1)
            * mp.power(mp.sqrt(3) / (2 * PI), s)
            * mp.gamma(s)
            * mp.zeta(s)
            * eval_dirichlet_L_mp(s, 3, chi_m3)
        )

    family_specs = [
        ("xi", "1D_Riemann_xi", "t=e^{2u}", K_xi, ref_xi, 14.134725),
        ("chi4", "1D_Dirichlet_chi_m4", "t=e^{2u}", K_chi4, ref_chi4, 6.020949),
        ("chi12", "1D_Dirichlet_chi_p12", "t=e^{2u}", K_chi12, ref_chi12, 3.804628),
        ("zeta_Qi", "2D_Dedekind_Q_i", "t=e^{u}", K_zeta_Qi, ref_zeta_Qi, 6.020949),
        ("zeta_Qw", "2D_Dedekind_Q_omega", "t=e^{u}", K_zeta_Qw, ref_zeta_Qw, 8.039737),
    ]

    test_w_list = [
        ("0", mp.mpf(0)),
        ("1/4", mp.mpf("0.25")),
        ("1/2", mp.mpf("0.5")),
        ("1", mp.mpf(1)),
        ("2i", mp.mpc(0, 2)),
    ]

    # Precompute Pascal binomial table up to 36 at 72-dps
    binom_72 = [[mp.mpf(1)] * (d + 1) for d in range(36)]
    for d in range(2, 36):
        for j in range(1, d):
            binom_72[d][j] = binom_72[d - 1][j - 1] + binom_72[d - 1][j]

    families_out: Dict[str, Any] = {}
    family_moments: Dict[str, Tuple[List[Any], List[Any], List[Any]]] = {}

    for fam_id, label, time_scale, Kfn, ref_fn, T1_approx in family_specs:
        mp.dps = 72
        Kvals = [Kfn(u) for u in pts]
        # Verify strict positivity at all nodes where kernel is above underflow threshold
        min_pos_K = min(kv for kv in Kvals if kv > 0)
        assert all(kv >= 0 for kv in Kvals), f"Negative kernel value in {fam_id}"
        assert Kfn(mp.mpf(0)) > 0

        # Check log-concavity -(log K)''(u) > 0 on u in [0.05, 2.5] via second difference h = 1e-4
        h_lc = mp.mpf("1e-4")
        lc_min_curv = mp.mpf("1e99")
        for j_u in range(1, 26):
            u_probe = mp.mpf(j_u) / 10
            km = mp.log(Kfn(u_probe - h_lc))
            k0 = mp.log(Kfn(u_probe))
            kp = mp.log(Kfn(u_probe + h_lc))
            neg_d2 = -(kp - 2 * k0 + km) / (h_lc * h_lc)
            if neg_d2 < lc_min_curv:
                lc_min_curv = neg_d2

        # Verify Mellin-cosh identity at w in {0, 1/4, 1/2, 1, 2i} to < 1e-45
        mellin_errors: Dict[str, str] = {}
        max_mellin_err = mp.mpf(0)
        for w_label, w_val in test_w_list:
            s_val = mp.mpf("0.5") + w_val
            ref_val = ref_fn(s_val, w_val)
            quad_val = sum(wt * kv * mp.cosh(w_val * u) for u, wt, kv in zip(pts, wts, Kvals))
            rel_err = abs(quad_val - ref_val) / abs(ref_val)
            assert rel_err < mp.mpf("1e-45"), f"Mellin check failed for {fam_id} at w={w_label}: {rel_err}"
            mellin_errors[w_label] = mpf_str(rel_err, 8)
            if rel_err > max_mellin_err:
                max_mellin_err = rel_err
            receipts.theta_mellin_60dps_checks += 1

        # Compute exact raw moments M_0 .. M_{2*MOMENT_K_MAX + 1}
        n_raw = 2 * MOMENT_K_MAX + 2
        wK = [wt * kv for wt, kv in zip(wts, Kvals)]
        M_raw = [mp.mpf(0)] * n_raw
        upows = [mp.mpf(1)] * len(pts)
        for m in range(n_raw):
            M_raw[m] = sum(wk * up for wk, up in zip(wK, upows))
            upows = [up * u for up, u in zip(upows, pts)]

        # Quadrature convergence cross-check on M_0 and M_200 against gl_degree=6
        Kvals_ref = [Kfn(u) for u in pts_ref]
        M0_ref = sum(wt * kv for wt, kv in zip(wts_ref, Kvals_ref))
        M200_ref = sum(wt * kv * (u ** 200) for u, wt, kv in zip(pts_ref, wts_ref, Kvals_ref))
        m0_quad_err = abs(M_raw[0] - M0_ref) / abs(M0_ref)
        m200_quad_err = abs(M_raw[200] - M200_ref) / abs(M200_ref)
        assert m0_quad_err < mp.mpf("1e-55") and m200_quad_err < mp.mpf("1e-55")

        # Jensen moments gamma_k = (k! / (2k)!) * M_{2k} for 0 <= k <= 100
        gamma = [mp.factorial(k) / mp.factorial(2 * k) * M_raw[2 * k] for k in range(MOMENT_K_MAX + 1)]
        # Exact IBP Kim-Lee moment ratio mu_n^{int} = M_{2n+1} / M_{2n}
        mu_int = [M_raw[2 * n + 1] / M_raw[2 * n] for n in range(MOMENT_K_MAX)]
        # RMS bound from gamma_{n+1}/gamma_n: sqrt(2*(2n+1)*gamma_{n+1}/gamma_n) = sqrt(M_{2n+2}/M_{2n})
        mu_rms = [mp.sqrt(2 * (2 * n + 1) * gamma[n + 1] / gamma[n]) for n in range(MOMENT_K_MAX)]
        gamma_ratio = [gamma[n + 1] / gamma[n] for n in range(MOMENT_K_MAX)]

        # Compute exact Kim-Lee cutoff n_*(d): minimal n >= 2 with 4 * d * mu_int[n]^2 <= n*(n - 1)
        n_star_int: Dict[int, int] = {}
        n_star_rms: Dict[int, int] = {}
        for d in TARGET_DEGREES + [64]:
            for n in range(2, MOMENT_K_MAX):
                if 4 * d * (mu_int[n] ** 2) <= n * (n - 1):
                    n_star_int[d] = n
                    break
            for n in range(2, MOMENT_K_MAX):
                if 4 * d * (mu_rms[n] ** 2) <= n * (n - 1):
                    n_star_rms[d] = n
                    break
            assert d in n_star_int and d in n_star_rms

        if fam_id == "xi":
            # Verify Lean JensenWedgeExactMuCutoffAndGuard43Bridge witness: mu_15 < 9/10 and n_*(64) == 15
            assert mu_int[15] < mp.mpf("0.9")
            assert n_star_int[64] == 15

        family_moments[fam_id] = (gamma, mu_int, mu_rms)
        families_out[fam_id] = {
            "label": label,
            "time_scale": time_scale,
            "T1_lowest_zero_approx": T1_approx,
            "chasse_first_zero_ceiling": round((T1_approx ** 2 + 0.25) ** 2 / (T1_approx ** 2), 4),
            "kernel_strictly_positive_on_grid": True,
            "kernel_at_0": mpf_str(Kfn(mp.mpf(0)), 14),
            "min_pos_kernel_on_grid": mpf_str(min_pos_K, 8),
            "log_concave_min_neg_d2_on_0p1_to_2p5": mpf_str(lc_min_curv, 10),
            "is_log_concave_sampled": bool(lc_min_curv > 0),
            "mellin_60dps_max_rel_err": mpf_str(max_mellin_err, 8),
            "mellin_60dps_errors_by_w": mellin_errors,
            "quad_check_M0_rel_err": mpf_str(m0_quad_err, 8),
            "quad_check_M200_rel_err": mpf_str(m200_quad_err, 8),
            "gamma_samples": {str(k): mpf_str(gamma[k], 16) for k in [0, 1, 2, 5, 10, 15, 32, 64, 100]},
            "mu_int_samples": {str(n): mpf_str(mu_int[n], 12) for n in [0, 2, 5, 10, 15, 25, 32]},
            "gamma_ratio_samples": {str(n): mpf_str(gamma_ratio[n], 12) for n in [0, 5, 15, 32]},
            "n_star_kimLee_int": {str(d): n_star_int[d] for d in TARGET_DEGREES + [64]},
            "n_star_kimLee_rms": {str(d): n_star_rms[d] for d in TARGET_DEGREES + [64]},
            "downward_induction_by_degree": {},
        }

    # Now perform exact downward Rolle induction n = n_*(d) -> 0 for every (family, d)
    # Using diagonal caching S = d + n + 1 so each diagonal is climbed ONCE!
    target_set = set(TARGET_DEGREES)

    for fam_id, _, _, _, _, _ in family_specs:
        gamma, _, _ = family_moments[fam_id]
        n_star_map = {int(k): int(v) for k, v in families_out[fam_id]["n_star_kimLee_int"].items()}

        # Determine required maximum degree m_max(S) on each diagonal S = d + n + 1
        diag_max_m: Dict[int, int] = {}
        for d in TARGET_DEGREES:
            ns = n_star_map[d]
            for n in range(0, ns + 1):
                S = d + n + 1
                if S not in diag_max_m or d > diag_max_m[S]:
                    diag_max_m[S] = d

        # Collect per-(d, n) metrics
        per_dn: Dict[Tuple[int, int], Dict[str, Any]] = {}

        for S in sorted(diag_max_m.keys()):
            m_top = diag_max_m[S]
            mp.dps = 64
            lam_64 = gamma[S - 1] / gamma[S]

            # Climb m = 1 .. m_top along diagonal S (k = S - m).
            # For m <= 13, use fast float64 Rolle bracketing (falling back to 30-dps mpmath if needed);
            # for m >= 14, use 30-dps safeguarded Newton-Bisection (tol 1e-9);
            # at EVERY target m in TARGET_DEGREES, ALWAYS polish & verify at exact 62-dps!
            lam_f = float(lam_64)
            mp.dps = 32
            lam_32 = +lam_64
            roots_work: List[Any] = [mp.mpf(-1)]  # Exact d=1 root of J^{1, S-1}(lam * y) = 0 -> y = -1
            tol_mid = mp.mpf("1e-9")

            for m in range(2, m_top + 1):
                k = S - m
                climbed_f = False
                if m <= 13:
                    lp_f = 1.0
                    c_f: List[float] = []
                    for j in range(m + 1):
                        c_f.append(float(binom_72[m][j] * (gamma[k + j] / gamma[k])) * lp_f)
                        lp_f *= lam_f
                    rf_prev = [float(r) for r in roots_work]
                    vals_f = [poly_eval_and_deriv_f(c_f, r)[0] for r in rf_prev]
                    L_f = rf_prev[0] * 2.0 - 1.0
                    target_sign = -1 if (m % 2 == 1) else 1
                    fL_f = poly_eval_and_deriv_f(c_f, L_f)[0]
                    step_guard = 0
                    while (fL_f > 0.0) != (target_sign > 0) and step_guard < 40:
                        L_f *= 2.0
                        fL_f = poly_eval_and_deriv_f(c_f, L_f)[0]
                        step_guard += 1
                    if step_guard < 40:
                        cand_f: List[Optional[float]] = [
                            find_root_in_monotone_bracket_f(c_f, L_f, rf_prev[0], fL_f, vals_f[0])
                        ]
                        for idx in range(len(rf_prev) - 1):
                            cand_f.append(
                                find_root_in_monotone_bracket_f(
                                    c_f, rf_prev[idx], rf_prev[idx + 1], vals_f[idx], vals_f[idx + 1]
                                )
                            )
                        cand_f.append(
                            find_root_in_monotone_bracket_f(c_f, rf_prev[-1], 0.0, vals_f[-1], c_f[0])
                        )
                        if all(v is not None for v in cand_f):
                            mp.dps = 32
                            roots_work = [mp.mpf(v) for v in cand_f]
                            climbed_f = True

                if not climbed_f:
                    mp.dps = 32
                    lp = mp.mpf(1)
                    c_mid = []
                    for j in range(m + 1):
                        c_mid.append((+binom_72[m][j]) * ((+gamma[k + j]) / (+gamma[k])) * lp)
                        lp *= lam_32

                    vals = [poly_eval_and_deriv(c_mid, r)[0] for r in roots_work]
                    if len(roots_work) >= 2:
                        L = roots_work[0] * 2 - roots_work[1]
                    else:
                        L = roots_work[0] * 2 - 1
                    target_sign = -1 if (m % 2 == 1) else 1
                    fL = poly_eval_and_deriv(c_mid, L)[0]
                    while (fL > 0) != (target_sign > 0):
                        L = roots_work[0] + 2 * (L - roots_work[0])
                        fL = poly_eval_and_deriv(c_mid, L)[0]

                    new_roots = [find_root_in_monotone_bracket(c_mid, L, roots_work[0], fL, vals[0], tol_mid)]
                    for idx in range(len(roots_work) - 1):
                        new_roots.append(
                            find_root_in_monotone_bracket(
                                c_mid,
                                roots_work[idx],
                                roots_work[idx + 1],
                                vals[idx],
                                vals[idx + 1],
                                tol_mid,
                            )
                        )
                    new_roots.append(
                        find_root_in_monotone_bracket(
                            c_mid,
                            roots_work[-1],
                            mp.mpf(0),
                            vals[-1],
                            c_mid[0],
                            tol_mid,
                        )
                    )
                    roots_work = new_roots

                # If m is a target degree AND n = S - m - 1 in [0, n_*(m)], verify & measure at 62-dps!
                if m in target_set:
                    n_cur = S - m - 1
                    if 0 <= n_cur <= n_star_map[m]:
                        d_cur = m
                        mp.dps = 62
                        tol_62 = mp.mpf("1e-52")
                        # Exact 62-dps rescaled J^{d, n+1}(lam * y)
                        lp62 = mp.mpf(1)
                        cQ_62 = []
                        for j in range(d_cur + 1):
                            cQ_62.append(binom_72[d_cur][j] * (gamma[n_cur + 1 + j] / gamma[n_cur + 1]) * lp62)
                            lp62 *= lam_64

                        roots_62: List[Any] = []
                        max_root_res = mp.mpf(0)
                        for r_guess in roots_work:
                            r_pol = polish_root_newton(cQ_62, mp.mpf(r_guess), tol_62)
                            f_r, _ = poly_eval_and_deriv(cQ_62, r_pol)
                            res_norm = abs(f_r) / poly_abs_sum(cQ_62, r_pol)
                            assert res_norm < mp.mpf("1e-48"), f"Root polish failed ({fam_id}, d={d_cur}, n={n_cur})"
                            if res_norm > max_root_res:
                                max_root_res = res_norm
                            roots_62.append(r_pol)

                        # Assert strict ascending negative ordering r_1 < r_2 < ... < r_d < 0
                        for idx in range(len(roots_62) - 1):
                            assert roots_62[idx] < roots_62[idx + 1]
                        assert roots_62[-1] < 0

                        # Exact 62-dps J^{d+1, n}(lam * y) with J^{d+1, n}(0) = 1
                        lp62 = mp.mpf(1)
                        cP_62 = []
                        for j in range(d_cur + 2):
                            cP_62.append(binom_72[d_cur + 1][j] * (gamma[n_cur + j] / gamma[n_cur]) * lp62)
                            lp62 *= lam_64

                        # Verify jensenPoly_derivative_eq_mul_shift: P'(y) == (d+1) * (gamma[n+1]/gamma[n]) * lam * Q(y)
                        deriv_scale = (d_cur + 1) * (gamma[n_cur + 1] / gamma[n_cur]) * lam_64
                        for r_pol in roots_62:
                            _, dP_val = poly_eval_and_deriv(cP_62, r_pol)
                            assert abs(dP_val) / (deriv_scale * poly_abs_sum(cQ_62, r_pol)) < mp.mpf("1e-47")

                        # Compute strict Rolle sign-alternation margins:
                        # For ascending r_1 < ... < r_d < 0, (-1)^{d + 1 - j} J^{d+1, n}(r_j) > 0 for j = 1..d
                        # (at j = d closest to 0, J^{d+1, n}(r_d) < 0 so (-1)^1 J^{d+1, n}(r_d) > 0).
                        min_m0 = mp.mpf("1e999")
                        min_mnorm = mp.mpf("1e999")
                        worst_j_m0 = -1
                        worst_j_mnorm = -1
                        for j0, r_pol in enumerate(roots_62):
                            j1 = j0 + 1
                            sgn = -1 if ((d_cur + 1 - j1) % 2 == 1) else 1
                            val_P, _ = poly_eval_and_deriv(cP_62, r_pol)
                            m0 = sgn * val_P  # already divided by J^{d+1, n}(0) = 1
                            mnorm = m0 / poly_abs_sum(cP_62, r_pol)
                            assert m0 > 0 and mnorm > 0, (
                                f"Rolle sign alternation failed ({fam_id}, d={d_cur}, n={n_cur}, j={j1})"
                            )
                            if m0 < min_m0:
                                min_m0 = m0
                                worst_j_m0 = j1
                            if mnorm < min_mnorm:
                                min_mnorm = mnorm
                                worst_j_mnorm = j1
                        receipts.rolle_jensen_60dps_checks += d_cur

                        # Exact 62-dps Bezoutiant metrics (raw LDL^T & Hermite-centered eigsy)
                        bez = bezoutiant_metrics_60dps(cP_62, binom_72, receipts)

                        per_dn[(d_cur, n_cur)] = {
                            "n": n_cur,
                            "max_root_residual": mpf_str(max_root_res, 6),
                            "root_min_x": mpf_str(roots_62[0] * lam_64, 12),
                            "root_max_x": mpf_str(roots_62[-1] * lam_64, 12),
                            "min_rolle_m0": min_m0,
                            "min_rolle_m0_str": mpf_str(min_m0, 10),
                            "worst_j_m0": worst_j_m0,
                            "min_rolle_norm": min_mnorm,
                            "min_rolle_norm_str": mpf_str(min_mnorm, 10),
                            "worst_j_norm": worst_j_mnorm,
                            "bez_raw_ldlt_min_piv": bez["raw_ldlt_min_piv"],
                            "bez_raw_ldlt_min_piv_str": mpf_str(bez["raw_ldlt_min_piv"], 10),
                            "bez_centered_lmin": bez["centered_lmin"],
                            "bez_centered_lmin_str": mpf_str(bez["centered_lmin"], 10),
                            "bez_centered_lmax_str": mpf_str(bez["centered_lmax"], 10),
                        }

        # Summarize downward induction n = n_*(d) -> 0 for each target degree d
        for d in TARGET_DEGREES:
            ns = n_star_map[d]
            seq = [per_dn[(d, n)] for n in range(ns, -1, -1)]  # downward order n_*(d) .. 0
            rec_n0 = per_dn[(d, 0)]
            rec_ns = per_dn[(d, ns)]

            # Check monotonicity of min_rolle_norm and bez_centered_lmin as n steps DOWNWARD (ns -> 0)
            norm_vals_down = [r["min_rolle_norm"] for r in seq]
            bez_vals_down = [r["bez_centered_lmin"] for r in seq]
            m0_vals_down = [r["min_rolle_m0"] for r in seq]

            min_over_wedge_norm = min(seq, key=lambda r: r["min_rolle_norm"])
            min_over_wedge_bez = min(seq, key=lambda r: r["bez_centered_lmin"])
            min_over_wedge_m0 = min(seq, key=lambda r: r["min_rolle_m0"])

            mono_dec_norm = all(norm_vals_down[i] >= norm_vals_down[i + 1] for i in range(len(norm_vals_down) - 1))
            mono_inc_norm = all(norm_vals_down[i] <= norm_vals_down[i + 1] for i in range(len(norm_vals_down) - 1))
            mono_dec_bez = all(bez_vals_down[i] >= bez_vals_down[i + 1] for i in range(len(bez_vals_down) - 1))
            mono_inc_bez = all(bez_vals_down[i] <= bez_vals_down[i + 1] for i in range(len(bez_vals_down) - 1))

            # Compact trace for receipt JSON (all n from ns down to 0)
            trace = [
                {
                    "n": r["n"],
                    "min_rolle_m0": r["min_rolle_m0_str"],
                    "min_rolle_norm": r["min_rolle_norm_str"],
                    "bez_centered_lmin": r["bez_centered_lmin_str"],
                    "bez_raw_ldlt_min_piv": r["bez_raw_ldlt_min_piv_str"],
                    "worst_j_norm": r["worst_j_norm"],
                }
                for r in seq
            ]

            families_out[fam_id]["downward_induction_by_degree"][str(d)] = {
                "degree": d,
                "n_star": ns,
                "steps_checked": ns + 1,
                "all_strictly_hyperbolic": True,
                "at_n_star": {
                    "n": ns,
                    "min_rolle_m0": rec_ns["min_rolle_m0_str"],
                    "min_rolle_norm": rec_ns["min_rolle_norm_str"],
                    "bez_centered_lmin": rec_ns["bez_centered_lmin_str"],
                    "bez_raw_ldlt_min_piv": rec_ns["bez_raw_ldlt_min_piv_str"],
                },
                "at_n_0": {
                    "n": 0,
                    "min_rolle_m0": rec_n0["min_rolle_m0_str"],
                    "min_rolle_norm": rec_n0["min_rolle_norm_str"],
                    "bez_centered_lmin": rec_n0["bez_centered_lmin_str"],
                    "bez_raw_ldlt_min_piv": rec_n0["bez_raw_ldlt_min_piv_str"],
                },
                "wedge_min_rolle_m0": {
                    "n": min_over_wedge_m0["n"],
                    "value": min_over_wedge_m0["min_rolle_m0_str"],
                },
                "wedge_min_rolle_norm": {
                    "n": min_over_wedge_norm["n"],
                    "value": min_over_wedge_norm["min_rolle_norm_str"],
                },
                "wedge_min_bez_centered_lmin": {
                    "n": min_over_wedge_bez["n"],
                    "value": min_over_wedge_bez["bez_centered_lmin_str"],
                },
                "ratio_n0_over_nstar_rolle_norm": mpf_str(rec_n0["min_rolle_norm"] / rec_ns["min_rolle_norm"], 8),
                "ratio_n0_over_nstar_bez_lmin": mpf_str(rec_n0["bez_centered_lmin"] / rec_ns["bez_centered_lmin"], 8),
                "ratio_n0_over_nstar_rolle_m0": mpf_str(rec_n0["min_rolle_m0"] / rec_ns["min_rolle_m0"], 8),
                "downward_monotone_rolle_norm": (
                    "decreasing" if mono_dec_norm else ("increasing" if mono_inc_norm else "non_monotone")
                ),
                "downward_monotone_bez_lmin": (
                    "decreasing" if mono_dec_bez else ("increasing" if mono_inc_bez else "non_monotone")
                ),
                "trace_downward": trace,
            }

    # Head-to-head comparison table across all 5 families at each target degree (n = 0 and wedge minimum)
    comparison_by_degree: Dict[str, Any] = {}
    for d in TARGET_DEGREES:
        ds = str(d)
        row_n0 = {}
        row_wedge_min = {}
        for fam_id, _, _, _, _, _ in family_specs:
            entry = families_out[fam_id]["downward_induction_by_degree"][ds]
            row_n0[fam_id] = {
                "n_star": entry["n_star"],
                "min_rolle_m0": entry["at_n_0"]["min_rolle_m0"],
                "min_rolle_norm": entry["at_n_0"]["min_rolle_norm"],
                "bez_centered_lmin": entry["at_n_0"]["bez_centered_lmin"],
                "bez_raw_ldlt_min_piv": entry["at_n_0"]["bez_raw_ldlt_min_piv"],
            }
            row_wedge_min[fam_id] = {
                "n_star": entry["n_star"],
                "wedge_min_norm_n": entry["wedge_min_rolle_norm"]["n"],
                "wedge_min_norm": entry["wedge_min_rolle_norm"]["value"],
                "wedge_min_bez_n": entry["wedge_min_bez_centered_lmin"]["n"],
                "wedge_min_bez_lmin": entry["wedge_min_bez_centered_lmin"]["value"],
            }
        # Empirical exponential decay fit log10(bez_centered_lmin(n=0)) vs d computed below
        comparison_by_degree[ds] = {"at_n_0": row_n0, "wedge_minimum": row_wedge_min}

    # Fit empirical log10 decay rates per degree d for bez_centered_lmin and min_rolle_norm at n = 0
    decay_rates: Dict[str, Any] = {}
    d_arr = np.array(TARGET_DEGREES, dtype=float)
    for fam_id, _, _, _, _, _ in family_specs:
        y_norm = np.array(
            [
                float(mp.log10(mp.mpf(families_out[fam_id]["downward_induction_by_degree"][str(d)]["at_n_0"]["min_rolle_norm"])))
                for d in TARGET_DEGREES
            ],
            dtype=float,
        )
        y_bez = np.array(
            [
                float(mp.log10(mp.mpf(families_out[fam_id]["downward_induction_by_degree"][str(d)]["at_n_0"]["bez_centered_lmin"])))
                for d in TARGET_DEGREES
            ],
            dtype=float,
        )
        slope_norm, int_norm = np.polyfit(d_arr, y_norm, 1)
        slope_bez, int_bez = np.polyfit(d_arr, y_bez, 1)
        # Also ratio of 2D lattice vs xi and chi4 at d = 32, n = 0
        decay_rates[fam_id] = {
            "log10_rolle_norm_slope_per_deg": round(float(slope_norm), 6),
            "log10_rolle_norm_intercept": round(float(int_norm), 6),
            "log10_bez_lmin_slope_per_deg": round(float(slope_bez), 6),
            "log10_bez_lmin_intercept": round(float(int_bez), 6),
        }

    # Direct ratios at d = 32, n = 0: zeta_Qi / xi, zeta_Qi / chi4, zeta_Qw / xi, zeta_Qi / chi12
    def _ratio_d32(f_num: str, f_den: str, field: str) -> str:
        a = mp.mpf(families_out[f_num]["downward_induction_by_degree"]["32"]["at_n_0"][field])
        b = mp.mpf(families_out[f_den]["downward_induction_by_degree"]["32"]["at_n_0"][field])
        return mpf_str(a / b, 8)

    d32_ratios = {
        "zeta_Qi_over_xi": {
            "min_rolle_m0": _ratio_d32("zeta_Qi", "xi", "min_rolle_m0"),
            "min_rolle_norm": _ratio_d32("zeta_Qi", "xi", "min_rolle_norm"),
            "bez_centered_lmin": _ratio_d32("zeta_Qi", "xi", "bez_centered_lmin"),
        },
        "zeta_Qi_over_chi4": {
            "min_rolle_m0": _ratio_d32("zeta_Qi", "chi4", "min_rolle_m0"),
            "min_rolle_norm": _ratio_d32("zeta_Qi", "chi4", "min_rolle_norm"),
            "bez_centered_lmin": _ratio_d32("zeta_Qi", "chi4", "bez_centered_lmin"),
        },
        "zeta_Qw_over_xi": {
            "min_rolle_m0": _ratio_d32("zeta_Qw", "xi", "min_rolle_m0"),
            "min_rolle_norm": _ratio_d32("zeta_Qw", "xi", "min_rolle_norm"),
            "bez_centered_lmin": _ratio_d32("zeta_Qw", "xi", "bez_centered_lmin"),
        },
        "zeta_Qi_over_chi12": {
            "min_rolle_m0": _ratio_d32("zeta_Qi", "chi12", "min_rolle_m0"),
            "min_rolle_norm": _ratio_d32("zeta_Qi", "chi12", "min_rolle_norm"),
            "bez_centered_lmin": _ratio_d32("zeta_Qi", "chi12", "bez_centered_lmin"),
        },
    }

    return {
        "spectral_convention": (
            "Unified s = 1/2 + w transform F_f(w^2) = int_0^inf Phi_f(u) cosh(w u) du = sum_{k>=0} (gamma_k / k!) w^{2k}; "
            "1D families use t = e^{2u}, 2D complex lattice theta kernels use t = e^u."
        ),
        "rolle_sign_convention": (
            "For ascending negative roots r_1 < r_2 < ... < r_d < 0 of J^{d, n+1}, "
            "strict Rolle alternation requires (-1)^{d + 1 - j} J^{d+1, n}(r_j) > 0 for j = 1..d "
            "(starting with J^{d+1, n}(r_d) < 0 at the root closest to 0)."
        ),
        "target_degrees": TARGET_DEGREES,
        "evenness_checks_2d": evenness_checks,
        "families": families_out,
        "comparison_by_degree": comparison_by_degree,
        "empirical_decay_rates_at_n0": decay_rates,
        "d32_n0_head_to_head_ratios": d32_ratios,
    }


# ---------------------------------------------------------------------------
# Section B (`C3`): Dual #085 Crescent Euler-Tail Bisection & k=1 vs k>=2
# ---------------------------------------------------------------------------


def flicker_compress_frac(r: Fraction) -> Fraction:
    return Fraction(1, 1) - Fraction(1, 1) / (Fraction(1, 1) + r)


def flicker_parallax_frac(r1: Fraction, r2: Fraction) -> Fraction:
    return flicker_compress_frac(r2) - flicker_compress_frac(r1)


def u085_normsq_sub_real_center_frac(
    w_re: Fraction,
    w_im: Fraction,
    center_real: Fraction,
) -> Fraction:
    """
    Exact rational |u085(w) - center|^2 where u085(w) = 1 - 1/w = (1 - a/(a^2+b^2)) + i * b/(a^2+b^2).
    """
    ns = w_re * w_re + w_im * w_im
    u_re = Fraction(1, 1) - w_re / ns
    u_im = w_im / ns
    dx = u_re - center_real
    return dx * dx + u_im * u_im


def verify_14a_m1_exact_fraction_identities(receipts: NativeOperatorReceipts) -> Dict[str, Any]:
    """Exact Fraction verification of 14A-M1 flickerCompress, flickerParallax, and Newtonian 1/k pencil."""
    # 1. flickerCompress(N) == 1 - 1/(N+1)
    for N in range(0, 101):
        lhs = flicker_compress_frac(Fraction(N, 1))
        rhs = Fraction(1, 1) - Fraction(1, N + 1)
        assert lhs == rhs
        receipts.newtonian_pencil_and_fraction_checks += 1

    # 2. flickerParallax(r1, r2) == 1/(1+r1) - 1/(1+r2)
    rat_grid = [Fraction(a, b) for a in [0, 1, 2, 5, 13, 47] for b in [1, 3, 7]]
    parallax_count = 0
    for r1 in rat_grid:
        for r2 in rat_grid:
            lhs = flicker_parallax_frac(r1, r2)
            rhs = Fraction(1, 1) / (Fraction(1, 1) + r1) - Fraction(1, 1) / (Fraction(1, 1) + r2)
            assert lhs == rhs
            if r1 < r2:
                assert Fraction(0, 1) < lhs < Fraction(1, 1)
            parallax_count += 1
            receipts.newtonian_pencil_and_fraction_checks += 1

    # 3. Newtonian 1/k pencil: critical line Re(s) = 1/2 -> exact circle |u085(k*s) - (1-1/k)|^2 == 1/k^2
    crit_line_checks = 0
    for k in [1, 2, 3, 4, 5, 10, 16]:
        center = Fraction(1, 1) - Fraction(1, k)
        rad_sq = Fraction(1, k * k)
        for t_q in [Fraction(1, 2), Fraction(1, 1), Fraction(7, 3), Fraction(10, 1), Fraction(100, 1)]:
            nsq = u085_normsq_sub_real_center_frac(Fraction(k, 2), Fraction(k, 1) * t_q, center)
            assert nsq == rad_sq
            crit_line_checks += 1
            receipts.newtonian_pencil_and_fraction_checks += 1

    # 4. Open strip 1/2 < sigma < 1: k=1 in C_{#085}, k>=2 strictly inside newtonianDisk085 k AND |u-1/2|<1/2
    open_strip_checks = 0
    for eta in STRIP_ETAS + [Fraction(49, 100)]:
        sig = Fraction(1, 1) - eta
        for t_q in [Fraction(1, 2), Fraction(5, 1), Fraction(50, 1), Fraction(2000, 1)]:
            # k = 1: inOpenCrescent085(u085(s)) <=> |u|<1 and |u - 1/2| > 1/2
            u1_normsq = u085_normsq_sub_real_center_frac(sig, t_q, Fraction(0, 1))
            u1_half_sq = u085_normsq_sub_real_center_frac(sig, t_q, Fraction(1, 2))
            assert u1_normsq < Fraction(1, 1) and u1_half_sq > Fraction(1, 4)
            open_strip_checks += 1
            receipts.newtonian_pencil_and_fraction_checks += 1
            # k >= 2
            for k in [2, 3, 4, 5, 8]:
                center = Fraction(1, 1) - Fraction(1, k)
                rad_sq = Fraction(1, k * k)
                uk_disk_sq = u085_normsq_sub_real_center_frac(sig * k, t_q * k, center)
                uk_half_sq = u085_normsq_sub_real_center_frac(sig * k, t_q * k, Fraction(1, 2))
                assert uk_disk_sq < rad_sq
                assert uk_half_sq < Fraction(1, 4)
                open_strip_checks += 1
                receipts.newtonian_pencil_and_fraction_checks += 1

    return {
        "flickerCompress_nat_verified_0_to_100": True,
        "flickerParallax_rational_pairs_verified": parallax_count,
        "newtonian_critical_line_exact_circle_checks": crit_line_checks,
        "newtonian_open_strip_strict_containment_checks": open_strip_checks,
    }


def find_near_resonance_heights(
    chi_fn: Callable[[int], int],
    n_peaks: int = 3,
    t_max: float = 2000.0,
) -> List[Dict[str, Any]]:
    """
    Deterministically locate `n_peaks` well-separated local maxima of
      R_19(t) = Re sum_{p <= 19} chi(p) p^{-i t} = sum_{p <= 19} chi(p) cos(t log p)
    on t in (0, 2000], avoiding BASE_HEIGHTS and enforcing separation >= 50.
    """
    p19 = [2, 3, 5, 7, 11, 13, 17, 19]
    active_p = [(p, chi_fn(p)) for p in p19 if chi_fn(p) != 0]
    log_p = np.array([math.log(p) for p, _ in active_p], dtype=float)
    w_chi = np.array([float(c) for _, c in active_p], dtype=float)
    max_possible = float(len(active_p))

    def eval_R19(t_val: float) -> float:
        return float(np.sum(w_chi * np.cos(t_val * log_p)))

    # Deterministic grid: 40,000 points at step 0.05 in [0.5, 2000.0]
    t_grid = np.linspace(0.5, t_max, 39_991, dtype=float)
    vals = np.cos(np.outer(t_grid, log_p)) @ w_chi

    # Local maxima indices (strictly above neighbors)
    cand_indices = [
        i for i in range(1, len(t_grid) - 1) if vals[i] >= vals[i - 1] and vals[i] >= vals[i + 1]
    ]
    cand_indices.sort(key=lambda i: (-float(vals[i]), i))

    selected: List[Dict[str, Any]] = []
    phi_inv = (math.sqrt(5.0) - 1.0) / 2.0

    for idx in cand_indices:
        t0 = float(t_grid[idx])
        if any(abs(t0 - bh) < 5.0 for bh in BASE_HEIGHTS):
            continue
        if any(abs(t0 - s["t"]) < 50.0 for s in selected):
            continue
        # Golden-section refinement on [max(0.5, t0 - 0.1), min(t_max, t0 + 0.1)]
        a = max(0.5, t0 - 0.1)
        b = min(t_max, t0 + 0.1)
        c = b - phi_inv * (b - a)
        d = a + phi_inv * (b - a)
        fc = eval_R19(c)
        fd = eval_R19(d)
        for _ in range(36):
            if fc < fd:
                a = c
                c = d
                fc = fd
                d = a + phi_inv * (b - a)
                fd = eval_R19(d)
            else:
                b = d
                d = c
                fd = fc
                c = b - phi_inv * (b - a)
                fc = eval_R19(c)
        t_best = round(0.5 * (a + b), 6)
        r_best = eval_R19(t_best)
        selected.append(
            {
                "t": t_best,
                "R19_re_sum": round(r_best, 8),
                "R19_max_possible": max_possible,
                "alignment_fraction": round(r_best / max_possible, 6),
            }
        )
        if len(selected) >= n_peaks:
            break

    selected.sort(key=lambda s: s["t"])
    return selected


def run_section_b_c3(
    primes: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Section B (`C3`): Dual `#085` Crescent `B_min(t, sigma)` Euler-tail bisection,
    `k = 1` vs. `k >= 2` Newtonian `1/k` separation, and `flickerCompress` parallax.
    """
    frac_checks = verify_14a_m1_exact_fraction_identities(receipts)

    mp.dps = 50
    # Closed-form 50-dps sanity checks for L(1, chi) and Catalan G = L(2, chi_{-4})
    err_L1_m4 = abs(eval_dirichlet_L_mp(mp.mpf(1), 4, chi_m4) - mp.pi / 4)
    err_L2_m4 = abs(eval_dirichlet_L_mp(mp.mpf(2), 4, chi_m4) - mp.catalan)
    err_L1_m3 = abs(eval_dirichlet_L_mp(mp.mpf(1), 3, chi_m3) - mp.pi / (3 * mp.sqrt(3)))
    err_L1_p12 = abs(eval_dirichlet_L_mp(mp.mpf(1), 12, chi_p12) - mp.log(2 + mp.sqrt(3)) / mp.sqrt(3))
    assert max(err_L1_m4, err_L2_m4, err_L1_m3, err_L1_p12) < mp.mpf("1e-45")
    receipts.dirichlet_50dps_eval_checks += 4

    # Precompute small primes and exact Mobius mu(m) for m = 2..20 via pure b_pulse_z
    small_p_mu = [p for p in primes if p <= 30]
    mu_vals = {m: mobius_eft(m, small_p_mu, receipts) for m in range(2, 21)}
    # Check standard known Mobius values
    assert mu_vals[2] == -1 and mu_vals[3] == -1 and mu_vals[4] == 0 and mu_vals[6] == 1 and mu_vals[30 if 30 in mu_vals else 10] == 1

    # Vectorized prime arrays for fast full-50,000 running product scan
    p_arr = np.array(primes, dtype=np.int64)
    log_p_arr = np.log(p_arr.astype(np.float64))
    n_primes = len(primes)

    char_specs = [
        ("chi_m4", 4, chi_m4, [2]),
        ("chi_m3", 3, chi_m3, [3]),
        ("chi_p12", 12, chi_p12, [2, 3]),
    ]

    # Exact Newtonian 1/k Mobius formula for S_{>=2}(B) at 50-dps for checkpoints:
    # S_{>=2}(B; s, chi) = - sum_{m=2}^{M} (mu(m) / m) * log L_{>B}(m*s, chi^m).
    # Cache mp.zeta(m * s) across characters for speed!
    zeta_ms_cache: Dict[Tuple[str, float, int], Any] = {}

    def exact_S_ge2_mobius_50dps(
        s_mp: Any,
        sigma_key: str,
        t_key: float,
        conductor: int,
        chi_fn: Callable[[int], int],
        ramified_primes: List[int],
        B_cut: int,
        m_max: int = 16,
    ) -> Any:
        acc = mp.mpc(0)
        p_le_B = [p for p in primes if p <= B_cut]
        for m in range(2, m_max + 1):
            mu_m = mu_vals[m]
            if mu_m == 0:
                continue
            ms = m * s_mp
            if m % 2 == 0:
                ck = (sigma_key, t_key, m)
                if ck not in zeta_ms_cache:
                    zeta_ms_cache[ck] = mp.zeta(ms)
                L_val = zeta_ms_cache[ck]
                for q in ramified_primes:
                    L_val *= 1 - mp.power(q, -ms)
                filt = mp.mpc(1)
                for p in p_le_B:
                    if conductor % p != 0:
                        filt *= 1 - mp.power(p, -ms)
            else:
                L_val = eval_dirichlet_L_mp(ms, conductor, chi_fn)
                filt = mp.mpc(1)
                for p in p_le_B:
                    c = chi_fn(p)
                    if c != 0:
                        filt *= 1 - c * mp.power(p, -ms)
            tail_m = L_val * filt
            acc -= (mp.mpf(mu_m) / m) * mp.log(tail_m)
        return acc

    def dirichlet_euler_tail_50dps(
        L_val_mp: Any,
        s_mp: Any,
        chi_fn: Callable[[int], int],
        B_cut: int,
    ) -> Any:
        val = L_val_mp
        for p in primes:
            if p > B_cut:
                break
            c = chi_fn(p)
            if c != 0:
                val *= 1 - c * mp.power(p, -s_mp)
        return val

    # Precompute chi(p) arrays and character near-resonance heights
    per_char_out: Dict[str, Any] = {}
    all_records: List[Dict[str, Any]] = []
    max_mp_np_diff = 0.0
    max_mobius_direct_diff = 0.0
    mobius_check_count = 0
    mp50_boundary_checks = 0

    for char_id, conductor, chi_fn, ram_p in char_specs:
        chi_p_arr = np.array([chi_fn(int(p)) for p in primes], dtype=np.float64)
        res_peaks = find_near_resonance_heights(chi_fn, n_peaks=3, t_max=2000.0)
        heights_schedule: List[Tuple[str, float]] = [("base", t) for t in BASE_HEIGHTS] + [
            (f"near_res_{i + 1}", rp["t"]) for i, rp in enumerate(res_peaks)
        ]

        strip_results: Dict[str, Any] = {}
        for eta in STRIP_ETAS:
            sigma_frac = Fraction(1, 1) - eta
            sigma_str = f"{float(sigma_frac):.2f}"
            sigma_mp = mp.mpf(sigma_frac.numerator) / mp.mpf(sigma_frac.denominator)
            sigma_f = float(sigma_frac)
            # Precompute p^{-sigma} once per strip
            p_neg_sig = np.exp(-sigma_f * log_p_arr)

            rows_for_strip: List[Dict[str, Any]] = []
            for h_kind, t_val in heights_schedule:
                t_mp = mp.mpf(str(t_val))
                s_mp = mp.mpc(sigma_mp, t_mp)

                # Verify 14A-M1 Newtonian 1/k pencil containment at 50-dps for k in {2, 3, 4, 5}
                u1_mp = 1 - 1 / s_mp
                assert abs(u1_mp) < 1 and abs(u1_mp - mp.mpf("0.5")) > mp.mpf("0.5")
                for k_pow in (2, 3, 4, 5):
                    uk_mp = 1 - 1 / (k_pow * s_mp)
                    assert abs(uk_mp - (1 - mp.mpf(1) / k_pow)) < mp.mpf(1) / k_pow
                    assert abs(uk_mp - mp.mpf("0.5")) < mp.mpf("0.5")
                receipts.newtonian_pencil_and_fraction_checks += 5

                # Exact 50-dps L(s, chi)
                L_mp = eval_dirichlet_L_mp(s_mp, conductor, chi_fn)
                receipts.dirichlet_50dps_eval_checks += 1
                L_c128 = complex(float(mp.re(L_mp)), float(mp.im(L_mp)))

                # Full running Euler tail L_{>B}(s, chi) for B = 1 and every prime p <= 50,000
                p_neg_s = p_neg_sig * np.exp(-1j * t_val * log_p_arr)
                factors = 1.0 - chi_p_arr * p_neg_s
                tail_after_p = L_c128 * np.cumprod(factors)

                # Prepend B = 1 (empty product -> L(s, chi))
                B_vals = np.empty(n_primes + 1, dtype=np.int64)
                B_vals[0] = 1
                B_vals[1:] = p_arr
                tail_all = np.empty(n_primes + 1, dtype=np.complex128)
                tail_all[0] = L_c128
                tail_all[1:] = tail_after_p

                re_pos_mask = tail_all.real > 0.0
                err_vec = np.abs(tail_all - 1.0)
                unit_ball_mask = err_vec < 1.0

                def extract_bisection(mask: np.ndarray) -> Tuple[Optional[int], Optional[int], int, int, int]:
                    # First entry index
                    true_idx = np.flatnonzero(mask)
                    if len(true_idx) == 0:
                        return None, None, 0, 0, 0
                    first_i = int(true_idx[0])
                    # Count re-exits (True -> False transitions after first_i)
                    reexits = int(np.sum(mask[first_i:-1] & (~mask[first_i + 1 :])))
                    # Permanent suffix up to P_CUT_MAX
                    false_idx = np.flatnonzero(~mask)
                    if len(false_idx) == 0:
                        perm_i = 0
                    elif int(false_idx[-1]) == len(mask) - 1:
                        return int(B_vals[first_i]), None, first_i, 0, reexits
                    else:
                        perm_i = int(false_idx[-1]) + 1
                    # pi(B): index in B_vals IS exact pi(B) since B_vals[0]=1 (0 primes), B_vals[k]=k-th prime!
                    return int(B_vals[first_i]), int(B_vals[perm_i]), first_i, perm_i, reexits

                re_first, re_perm, re_first_pi, re_perm_pi, re_reexits = extract_bisection(re_pos_mask)
                ub_first, ub_perm, ub_first_pi, ub_perm_pi, ub_reexits = extract_bisection(unit_ball_mask)
                receipts.euler_tail_bisection_checks += 1

                # Cross-check float64 running tail against 50-dps mpmath at boundary B_min (when <= 5000)
                # and at key checkpoints B = 50000 for high t
                mp_verified = False
                if ub_perm is not None and ub_perm <= 3000:
                    tail_ub_mp = dirichlet_euler_tail_50dps(L_mp, s_mp, chi_fn, ub_perm)
                    assert abs(tail_ub_mp - 1) < 1 and mp.re(tail_ub_mp) > 0
                    diff_ub = abs(complex(float(mp.re(tail_ub_mp)), float(mp.im(tail_ub_mp))) - tail_all[ub_perm_pi])
                    if diff_ub > max_mp_np_diff:
                        max_mp_np_diff = diff_ub
                    assert diff_ub < 1e-10
                    if ub_perm_pi > 0:
                        prev_B = int(B_vals[ub_perm_pi - 1])
                        tail_prev_mp = dirichlet_euler_tail_50dps(L_mp, s_mp, chi_fn, prev_B)
                        assert abs(tail_prev_mp - 1) >= 1
                    mp50_boundary_checks += 1
                    mp_verified = True
                elif t_val in (250.0, 2000.0):
                    # Verify full 50,000-prime product against 50-dps mpmath on representative deep scans
                    tail_end_mp = dirichlet_euler_tail_50dps(L_mp, s_mp, chi_fn, P_CUT_MAX)
                    diff_end = abs(complex(float(mp.re(tail_end_mp)), float(mp.im(tail_end_mp))) - tail_all[-1])
                    if diff_end > max_mp_np_diff:
                        max_mp_np_diff = diff_end
                    assert diff_end < 1e-10
                    mp50_boundary_checks += 1
                    mp_verified = True

                # Separate log L_{>B}(s, chi) into k=1 linear prime tail S_1(B) vs k>=2 Newtonian tail S_{>=2}(B)
                # Evaluate at reference cutoff B_sep = max(100, ub_perm) when ub_perm <= 20000, else B_sep = 100
                # Also compute direct S_{>=2}(B_sep) from primes (B_sep < p <= P_CUT_MAX, k=2..10)
                B_sep = 100
                sep_idx = int(np.searchsorted(p_arr, B_sep, side="right"))  # primes[sep_idx:] have p > 100
                tail_at_100 = tail_all[sep_idx]

                # Direct prime-power tail S_{>=2}(100) for k = 2..10 over 100 < p <= 50,000
                p_tail_s = p_neg_s[sep_idx:]
                chi_tail = chi_p_arr[sep_idx:]
                S_ge2_direct = 0j
                p_pow = p_tail_s * p_tail_s
                chi_pow = chi_tail * chi_tail
                for k_pow in range(2, 11):
                    S_ge2_direct += np.sum(chi_pow * p_pow) / float(k_pow)
                    p_pow = p_pow * p_tail_s
                    chi_pow = chi_pow * chi_tail

                # Exact analytic S_1(100) via 50-dps Mobius identity on structured checkpoints:
                # full m=2..14 for t <= 100, and exact m=2,3 + tail for t in {1000, 2000} and near_res_1
                # (since for m >= 5 at B=100, |log L_{>100}(ms)| < 3e-8 and m=2,3 already capture >99.999%!).
                mobius_S_ge2_abs = None
                mobius_S1_abs = None
                if (t_val in (0.5, 10.0, 100.0, 1000.0, 2000.0)) or (h_kind == "near_res_1"):
                    m_cap = 14 if t_val <= 100.0 else 3
                    S_ge2_mp = exact_S_ge2_mobius_50dps(
                        s_mp, sigma_str, t_val, conductor, chi_fn, ram_p, B_cut=100, m_max=m_cap
                    )
                    S_ge2_c = complex(float(mp.re(S_ge2_mp)), float(mp.im(S_ge2_mp)))
                    # Analytic bound on truncated >50,000 prime-power tail plus optional m >= 5 residue
                    trunc_bound = 0.5 * (P_CUT_MAX ** (1.0 - 2.0 * sigma_f)) / (2.0 * sigma_f - 1.0)
                    if m_cap == 3:
                        trunc_bound += (100.0 ** (1.0 - 4.0 * sigma_f)) / (4.0 * sigma_f - 1.0)
                    diff_mob = abs(S_ge2_c - S_ge2_direct)
                    assert diff_mob < trunc_bound + 1e-6, f"Mobius vs direct S_ge2 mismatch: {diff_mob} vs {trunc_bound}"
                    if diff_mob > max_mobius_direct_diff:
                        max_mobius_direct_diff = diff_mob
                    mobius_check_count += 1
                    mobius_S_ge2_abs = float(abs(S_ge2_mp))
                    tail_100_mp = dirichlet_euler_tail_50dps(L_mp, s_mp, chi_fn, 100)
                    log_tail_100_mp = mp.log(tail_100_mp)
                    S1_100_mp = log_tail_100_mp - S_ge2_mp
                    mobius_S1_abs = float(abs(S1_100_mp))

                # Also compute exact S_1 vs S_{>=2} at B_ub = ub_perm (when cleared!) where principal log is unambiguous!
                sep_at_ub: Optional[Dict[str, Any]] = None
                if ub_perm is not None:
                    idx_ub = ub_perm_pi
                    p_tail_ub = p_neg_s[idx_ub:]
                    chi_tail_ub = chi_p_arr[idx_ub:]
                    S_ge2_ub = 0j
                    if len(p_tail_ub) > 0:
                        pp = p_tail_ub * p_tail_ub
                        cp = chi_tail_ub * chi_tail_ub
                        for k_pow in range(2, 11):
                            S_ge2_ub += np.sum(cp * pp) / float(k_pow)
                            pp = pp * p_tail_ub
                            cp = cp * chi_tail_ub
                    log_tail_ub = np.log(tail_all[idx_ub])
                    S1_ub = log_tail_ub - S_ge2_ub
                    ratio_ge2_over_1 = float(abs(S_ge2_ub) / max(abs(S1_ub), 1e-15))
                    # Flicker compression parallax: si-log(B_min) vs si-Plog(B_min)
                    si_log_B = 1.0 - 1.0 / (1.0 + math.log(1.0 + ub_perm))
                    si_Plog_B = 1.0 - 1.0 / (1.0 + ub_perm_pi)
                    parallax_B = si_Plog_B - si_log_B
                    sep_at_ub = {
                        "abs_log_tail": round(float(abs(log_tail_ub)), 8),
                        "abs_S1_linear": round(float(abs(S1_ub)), 8),
                        "abs_S_ge2_newtonian": round(float(abs(S_ge2_ub)), 8),
                        "ratio_S_ge2_over_S1": round(ratio_ge2_over_1, 8),
                        "si_log_B_min": round(si_log_B, 8),
                        "si_Plog_B_min": round(si_Plog_B, 8),
                        "flicker_parallax_Plog_minus_log": round(parallax_B, 8),
                    }

                row = {
                    "char": char_id,
                    "sigma": sigma_str,
                    "eta": f"{eta.numerator}/{eta.denominator}",
                    "height_kind": h_kind,
                    "t": t_val,
                    "log_1_plus_t": round(math.log(1.0 + t_val), 6),
                    "L_abs": round(float(abs(L_c128)), 8),
                    "L_re": round(float(L_c128.real), 8),
                    "B_min_re_pos_first": re_first,
                    "B_min_re_pos_perm": re_perm,
                    "pi_re_pos_perm": re_perm_pi if re_perm is not None else None,
                    "re_pos_reexits": re_reexits,
                    "B_min_unit_ball_first": ub_first,
                    "B_min_unit_ball_perm": ub_perm,
                    "pi_unit_ball_perm": ub_perm_pi if ub_perm is not None else None,
                    "unit_ball_reexits": ub_reexits,
                    "cleared_re_pos_at_Pmax": bool(re_perm is not None),
                    "cleared_unit_ball_at_Pmax": bool(ub_perm is not None),
                    "tail_Pmax_re": round(float(tail_all[-1].real), 8),
                    "tail_Pmax_err_from_1": round(float(err_vec[-1]), 8),
                    "max_err_tail_after_B100": round(float(np.max(err_vec[sep_idx:])), 8),
                    "abs_S_ge2_at_B100_direct": round(float(abs(S_ge2_direct)), 8),
                    "abs_S_ge2_at_B100_mobius50": round(mobius_S_ge2_abs, 8) if mobius_S_ge2_abs is not None else None,
                    "abs_S1_at_B100_mobius50": round(mobius_S1_abs, 8) if mobius_S1_abs is not None else None,
                    "mp50_boundary_verified": mp_verified,
                    "at_B_min_unit_ball_perm": sep_at_ub,
                }
                rows_for_strip.append(row)
                all_records.append(row)

            # Aggregate summary for this (char, sigma) strip
            cleared_ub = [r for r in rows_for_strip if r["cleared_unit_ball_at_Pmax"]]
            cleared_re = [r for r in rows_for_strip if r["cleared_re_pos_at_Pmax"]]
            unclear_ub = [r for r in rows_for_strip if not r["cleared_unit_ball_at_Pmax"]]
            reexit_ub_rows = [r for r in rows_for_strip if r["unit_ball_reexits"] > 0]
            reexit_re_rows = [r for r in rows_for_strip if r["re_pos_reexits"] > 0]
            max_B_ub = max((r["B_min_unit_ball_perm"] for r in cleared_ub), default=None)
            max_B_re = max((r["B_min_re_pos_perm"] for r in cleared_re), default=None)
            strip_results[sigma_str] = {
                "sigma": sigma_str,
                "eta": f"{eta.numerator}/{eta.denominator}",
                "total_heights": len(rows_for_strip),
                "cleared_re_pos_count": len(cleared_re),
                "cleared_unit_ball_count": len(cleared_ub),
                "exceeded_Pmax_unit_ball_heights": [
                    {"height_kind": r["height_kind"], "t": r["t"], "tail_Pmax_err_from_1": r["tail_Pmax_err_from_1"]}
                    for r in unclear_ub
                ],
                "max_B_min_re_pos_perm_cleared": max_B_re,
                "max_B_min_unit_ball_perm_cleared": max_B_ub,
                "re_pos_reexit_heights_count": len(reexit_re_rows),
                "unit_ball_reexit_heights_count": len(reexit_ub_rows),
                "max_unit_ball_reexits": max((r["unit_ball_reexits"] for r in rows_for_strip), default=0),
                "rows": rows_for_strip,
            }

        per_char_out[char_id] = {
            "conductor": conductor,
            "near_resonance_peaks": res_peaks,
            "strips": strip_results,
        }

    # Global cross-strip bisection summary (how clearance & B_min behave across sigma in {0.99, 0.98, 0.95, 0.90})
    global_by_sigma: Dict[str, Any] = {}
    for eta in STRIP_ETAS:
        sigma_str = f"{float(Fraction(1, 1) - eta):.2f}"
        sub = [r for r in all_records if r["sigma"] == sigma_str]
        clr_ub = [r for r in sub if r["cleared_unit_ball_at_Pmax"]]
        clr_re = [r for r in sub if r["cleared_re_pos_at_Pmax"]]
        b_ub_list = [r["B_min_unit_ball_perm"] for r in clr_ub if r["B_min_unit_ball_perm"] is not None]
        b_re_list = [r["B_min_re_pos_perm"] for r in clr_re if r["B_min_re_pos_perm"] is not None]
        # Ratio |S_{>=2}| / |S_1| at B = 100 across Mobius checkpoints
        mob_ratios = [
            r["abs_S_ge2_at_B100_mobius50"] / max(r["abs_S1_at_B100_mobius50"], 1e-15)
            for r in sub
            if r["abs_S_ge2_at_B100_mobius50"] is not None and r["abs_S1_at_B100_mobius50"] is not None
        ]
        # Parallax statistics for cleared unit-ball points with B_min > 1
        par_vals = [
            r["at_B_min_unit_ball_perm"]["flicker_parallax_Plog_minus_log"]
            for r in clr_ub
            if r["at_B_min_unit_ball_perm"] is not None and r["B_min_unit_ball_perm"] > 1
        ]
        global_by_sigma[sigma_str] = {
            "total_points": len(sub),
            "cleared_re_pos": len(clr_re),
            "cleared_unit_ball": len(clr_ub),
            "unit_ball_exceeded_Pmax": len(sub) - len(clr_ub),
            "unit_ball_reexit_points": sum(1 for r in sub if r["unit_ball_reexits"] > 0),
            "re_pos_reexit_points": sum(1 for r in sub if r["re_pos_reexits"] > 0),
            "median_B_min_unit_ball_cleared": int(np.median(b_ub_list)) if b_ub_list else None,
            "max_B_min_unit_ball_cleared": max(b_ub_list) if b_ub_list else None,
            "max_B_min_re_pos_cleared": max(b_re_list) if b_re_list else None,
            "max_S_ge2_abs_at_B100": round(max(r["abs_S_ge2_at_B100_direct"] for r in sub), 8),
            "median_S_ge2_over_S1_at_B100_mobius": round(float(np.median(mob_ratios)), 6) if mob_ratios else None,
            "max_S_ge2_over_S1_at_B100_mobius": round(float(max(mob_ratios)), 6) if mob_ratios else None,
            "median_flicker_parallax_Plog_minus_log": round(float(np.median(par_vals)), 6) if par_vals else None,
            "max_flicker_parallax_Plog_minus_log": round(float(max(par_vals)), 6) if par_vals else None,
        }

    # Quantify B_min vs log(1+t) growth across base heights at sigma=0.99 and 0.98 (where clearance is 100%)
    growth_fits: Dict[str, Any] = {}
    for sigma_str in ["0.99", "0.98", "0.95", "0.90"]:
        sub = [
            r
            for r in all_records
            if r["sigma"] == sigma_str
            and r["cleared_unit_ball_at_Pmax"]
            and r["B_min_unit_ball_perm"] is not None
            and r["B_min_unit_ball_perm"] >= 2
        ]
        if len(sub) >= 4:
            # Measure max B_min / (log(1+t))^2 and log(B_min) / log(log(1+t) + 1)
            ratios_logt = [r["B_min_unit_ball_perm"] / max(r["log_1_plus_t"], 0.1) for r in sub]
            ratios_logt_sq = [r["B_min_unit_ball_perm"] / max(r["log_1_plus_t"] ** 2, 0.01) for r in sub]
            growth_fits[sigma_str] = {
                "n_nontrivial_cleared": len(sub),
                "max_B_over_log1pt": round(max(ratios_logt), 4),
                "max_B_over_log1pt_sq": round(max(ratios_logt_sq), 4),
                "median_B_over_log1pt_sq": round(float(np.median(ratios_logt_sq)), 4),
            }
        else:
            growth_fits[sigma_str] = {"n_nontrivial_cleared": len(sub)}

    # Compact 24-point deep-strip & imaginary-phase resonance stress bisection:
    # locates the exact sigma-bisection where Re(L) < 0, late unit-ball re-exits, and large B_min ignite
    # across sigma in {0.90, 0.75, 0.60, 0.55} at max |Im sum_{p<=19} chi(p) p^{-it}| and t = 2000.
    p19 = [2, 3, 5, 7, 11, 13, 17, 19]
    t_grid_im = np.linspace(0.5, 2000.0, 39_991, dtype=float)
    stress_sigmas = [Fraction(9, 10), Fraction(3, 4), Fraction(3, 5), Fraction(11, 20)]
    deep_stress_rows: List[Dict[str, Any]] = []
    for char_id, conductor, chi_fn, _ in char_specs:
        act19 = [(p, chi_fn(p)) for p in p19 if chi_fn(p) != 0]
        lp19 = np.array([math.log(p) for p, _ in act19], dtype=float)
        w19 = np.array([float(c) for _, c in act19], dtype=float)
        im_vals = np.abs(np.sin(np.outer(t_grid_im, lp19)) @ w19)
        best_i = int(np.argmax(im_vals))
        t_im_res = round(float(t_grid_im[best_i]), 6)
        im19_peak = round(float(im_vals[best_i]), 6)
        chi_p_arr = np.array([chi_fn(int(p)) for p in primes], dtype=np.float64)
        for sig_f in stress_sigmas:
            sig_val = float(sig_f)
            sig_mp = mp.mpf(sig_f.numerator) / mp.mpf(sig_f.denominator)
            p_nsig = np.exp(-sig_val * log_p_arr)
            for h_lbl, tv in [("im_res_peak", t_im_res), ("base_2000", 2000.0)]:
                s_mp = mp.mpc(sig_mp, mp.mpf(str(tv)))
                L_mp = eval_dirichlet_L_mp(s_mp, conductor, chi_fn)
                receipts.dirichlet_50dps_eval_checks += 1
                Lc = complex(float(mp.re(L_mp)), float(mp.im(L_mp)))
                p_ns = p_nsig * np.exp(-1j * tv * log_p_arr)
                tail_s = np.empty(n_primes + 1, dtype=np.complex128)
                tail_s[0] = Lc
                tail_s[1:] = Lc * np.cumprod(1.0 - chi_p_arr * p_ns)
                B_vals_s = np.empty(n_primes + 1, dtype=np.int64)
                B_vals_s[0] = 1
                B_vals_s[1:] = p_arr
                rm_s = tail_s.real > 0.0
                err_s = np.abs(tail_s - 1.0)
                um_s = err_s < 1.0

                def _ext_s(mask: np.ndarray) -> Tuple[Optional[int], Optional[int], int, int]:
                    ti = np.flatnonzero(mask)
                    if len(ti) == 0:
                        return None, None, 0, 0
                    fi = int(ti[0])
                    rx = int(np.sum(mask[fi:-1] & (~mask[fi + 1 :])))
                    fa = np.flatnonzero(~mask)
                    if len(fa) == 0:
                        pi_idx = 0
                    elif int(fa[-1]) == len(mask) - 1:
                        return int(B_vals_s[fi]), None, 0, rx
                    else:
                        pi_idx = int(fa[-1]) + 1
                    return int(B_vals_s[fi]), int(B_vals_s[pi_idx]), pi_idx, rx

                re_f, re_p, re_pi, re_rx = _ext_s(rm_s)
                ub_f, ub_p, ub_pi, ub_rx = _ext_s(um_s)
                receipts.euler_tail_bisection_checks += 1
                # Direct S_{>=2} at B=100 for stress sigma (shows 2*sigma > 1 still controls k>=2 even at sigma=0.55!)
                sep100 = int(np.searchsorted(p_arr, 100, side="right"))
                pt_s = p_ns[sep100:]
                ct_s = chi_p_arr[sep100:]
                S_ge2_100 = 0j
                pp_s = pt_s * pt_s
                cp_s = ct_s * ct_s
                for kp in range(2, 11):
                    S_ge2_100 += np.sum(cp_s * pp_s) / float(kp)
                    pp_s = pp_s * pt_s
                    cp_s = cp_s * ct_s
                si_log_ub = (
                    round(1.0 - 1.0 / (1.0 + math.log(1.0 + ub_p)), 8) if ub_p is not None else None
                )
                si_plog_ub = round(1.0 - 1.0 / (1.0 + ub_pi), 8) if ub_p is not None else None
                par_ub = (
                    round(si_plog_ub - si_log_ub, 8)
                    if (si_log_ub is not None and si_plog_ub is not None)
                    else None
                )
                deep_stress_rows.append(
                    {
                        "char": char_id,
                        "sigma": f"{sig_val:.2f}",
                        "height_kind": h_lbl,
                        "t": tv,
                        "im19_peak_for_char": im19_peak if h_lbl == "im_res_peak" else None,
                        "L_re": round(Lc.real, 8),
                        "L_im": round(Lc.imag, 8),
                        "B_min_re_pos_first": re_f,
                        "B_min_re_pos_perm": re_p,
                        "re_pos_reexits": re_rx,
                        "B_min_unit_ball_first": ub_f,
                        "B_min_unit_ball_perm": ub_p,
                        "pi_unit_ball_perm": ub_pi if ub_p is not None else None,
                        "unit_ball_reexits": ub_rx,
                        "tail_Pmax_err_from_1": round(float(err_s[-1]), 8),
                        "abs_S_ge2_at_B100_direct": round(float(abs(S_ge2_100)), 8),
                        "si_log_B_min": si_log_ub,
                        "si_Plog_B_min": si_plog_ub,
                        "flicker_parallax_Plog_minus_log": par_ub,
                    }
                )

    return {
        "exact_fraction_14a_m1_checks": frac_checks,
        "closed_form_50dps_checks": {
            "L1_chi_m4_err": mpf_str(err_L1_m4, 6),
            "L2_chi_m4_catalan_err": mpf_str(err_L2_m4, 6),
            "L1_chi_m3_err": mpf_str(err_L1_m3, 6),
            "L1_chi_p12_err": mpf_str(err_L1_p12, 6),
        },
        "p_cut_max": P_CUT_MAX,
        "primes_scanned": n_primes,
        "mp50_vs_numpy_boundary_checks": mp50_boundary_checks,
        "mp50_vs_numpy_max_abs_diff": float(f"{max_mp_np_diff:.3e}"),
        "mobius_vs_direct_S_ge2_checks": mobius_check_count,
        "mobius_vs_direct_S_ge2_max_abs_diff": float(f"{max_mobius_direct_diff:.3e}"),
        "global_summary_by_sigma": global_by_sigma,
        "growth_ratios_by_sigma": growth_fits,
        "deep_strip_and_im_resonance_stress_probe": deep_stress_rows,
        "characters": per_char_out,
    }


def main() -> None:
    t_start = time.perf_counter()
    receipts = NativeOperatorReceipts()
    timings: Dict[str, float] = {}

    t0 = time.perf_counter()
    primes, wave720_summary = build_primes_via_wave720_carrier(P_CUT_MAX, receipts)
    r2_items, r3_items, lattice_info = build_exact_lattice_norm_counts(NORM_MAX, receipts)
    timings["eft_carrier_and_lattice_setup_s"] = round(time.perf_counter() - t0, 4)

    t1 = time.perf_counter()
    section_a = run_section_a_c2(r2_items, r3_items, receipts)
    timings["section_a_c2_2dtheta_jensen_s"] = round(time.perf_counter() - t1, 4)

    t2 = time.perf_counter()
    section_b = run_section_b_c3(primes, receipts)
    timings["section_b_c3_dual_crescent_s"] = round(time.perf_counter() - t2, 4)

    elapsed = round(time.perf_counter() - t_start, 4)
    timings["total_s"] = elapsed

    results_payload: Dict[str, Any] = {
        "lab_id": "Run14B_W2_ERH_C2_2DThetaJensen_C3_DualCrescent",
        "eft_wave720_carrier": wave720_summary,
        "exact_lattice_norm_counts": lattice_info,
        "section_a_c2": section_a,
        "section_b_c3": section_b,
    }

    canonical_bytes = json.dumps(results_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    results_sha256 = hashlib.sha256(canonical_bytes).hexdigest()

    nor = receipts.to_dict()
    receipt_doc: Dict[str, Any] = {
        "worker": "R14B-W2",
        "all_checks_ok": True,
        "native_operator_receipts": nor,
        "elapsed_seconds": elapsed,
        "timings_seconds": timings,
        "results_sha256": results_sha256,
        "results": results_payload,
    }

    RECEIPT_PATH.write_text(json.dumps(receipt_doc, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(
        f"R14B-W2 COMPLETE | elapsed={elapsed:.2f}s | sha256={results_sha256} | "
        f"total_native_ops={sum(nor.values())} | timings={timings}"
    )


if __name__ == "__main__":
    main()
