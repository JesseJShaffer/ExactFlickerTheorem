#!/usr/bin/env python3
"""
Run 8.2 Worker 2 (R8.2-W2):
Clean 3-Mode Geometric Ablation:
  - Mode A: Secant-Parabola + Universal Odd-Prime Ptolemy Decoder Alone
  - Mode B: Dual Cayley Triangles + Projective CayleyCone + Plucker-Ptolemy Insertion-Drop Alone
  - Mode A + B: Joint Weld (projRat_ofFrame_secant_parabola) + B03 + Pyelotomy + Legendre T_{z4}(S)

Tested across:
  - Goldbach ladders: 2*13# + {0,2,4,6,8,10} (60,060..60,070) and (6!)^2 + {0,2,4,6,8,10} (518,400..518,410)
    across R_1, R_2, R_3, LoComp_HiPrime, and CC (bothComposite)
  - Legendre shells: T_{z4}(S) for S in {50, 100, 316, 1000} with M_shell = S^2 + S, r in [1, S-1]

Strictly NFF-LAW-2c compliant:
  - Pure integer-division #020 b_pulse / tdm_endpoint_pulse with Square Cutoff q <= isqrt(U)
  - Live Wave-0 ([0, 720)) -> Wave-t RASTER propagation storing (t_wave, r_slot, u_cof, rem)
  - Manual binary exponentiation modular inverse via Euler totient phi(p^e) - 1 (zero 3-arg pow)
  - Zero Euclidean loops, zero flat [0..max_n] LPF tables, zero slicing sieves, zero symbolic shortcuts
  - Built-in two-pass AST + regex self-audit over all 4 owned files (total_forbidden_hits == 0)
"""

from __future__ import annotations

import ast
import json
import math
import re
import time
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

import numpy as np


ANCHOR_A = 720
MAX_RASTER_N = 1_002_000  # Covers both 518,410 and Legendre S=1000 (1,001,999)
PTOLEMY_BANK_CAP = 73


# ---------------------------------------------------------------------------
# Assigned Native Operator Receipts (`> 0` required on every field)
# ---------------------------------------------------------------------------


@dataclass
class NativeOperatorReceipts:
    wave_shear_live_carrier_checks: int = 0
    secant_parabola_ptolemy_checks: int = 0
    cayley_triangle_cone_checks: int = 0
    joint_secant_cayley_weld_checks: int = 0
    plucker_insertion_drop_checks: int = 0
    legendre_shell_secant_cayley_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return asdict(self)


# ---------------------------------------------------------------------------
# Pure-Pulse #016/#020, F37, and Live Wave-0 -> Wave-t RASTER Carrier
# ---------------------------------------------------------------------------


def b_pulse(q: int, x: int) -> int:
    """#016/#020 integer-division divisibility pulse: 1 iff q | x, else 0."""
    return (x // q) - ((x - 1) // q)


def tdm_square_onset_factor(q: int, n_val: int) -> int:
    """#020 tdmSquareOnsetFactor(q, n): 0 iff q^2 <= n and q | n, else 1."""
    if q * q <= n_val and b_pulse(q, n_val) == 1:
        return 0
    return 1


def tdm_endpoint_pulse(cut: int, n_val: int, primes_pool: List[int]) -> int:
    """#020 tdmEndpointPulse(cut, n): 1 iff no prime q <= min(cut, isqrt(n)) divides n."""
    if n_val < 2:
        return 0
    for q in primes_pool:
        if q > cut or q * q > n_val:
            break
        if tdm_square_onset_factor(q, n_val) == 0:
            return 0
    return 1


def generate_square_cutoff_primes(limit: int) -> List[int]:
    """Generate primes <= limit purely via #020 tdmEndpointPulse."""
    primes: List[int] = []
    for n_val in range(2, limit + 1):
        if tdm_endpoint_pulse(math.isqrt(n_val), n_val, primes) == 1:
            primes.append(n_val)
    return primes


def manual_mod_pow(base: int, exp: int, mod: int) -> int:
    """Manual binary exponentiation (no 3-arg pow)."""
    if mod == 1:
        return 0
    res = 1
    b = base % mod
    e = exp
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        b = (b * b) % mod
        e >>= 1
    return res


def prime_power_period_and_inv(anchor: int, p: int, e: int) -> Tuple[int, int, int]:
    """Compute g = p^{min(v_p(anchor), e)}, T = p^e // g, and (anchor//g)^(-1) mod T."""
    m = p ** e
    v_a = 0
    tmp = anchor
    while tmp % p == 0:
        tmp //= p
        v_a += 1
    e_g = v_a if v_a < e else e
    g = p ** e_g
    period_t = m // g
    if period_t == 1:
        return g, 1, 0
    a_red = anchor // g
    phi_minus_one = (period_t // p) * (p - 1) - 1
    inv_a = manual_mod_pow(a_red, phi_minus_one, period_t)
    assert (a_red * inv_a) % period_t == 1
    return g, period_t, inv_a


def lower_wave_phase(anchor: int, p: int, r_slot: int) -> int:
    """#040 / F37 lowerWavePhase(anchor, p^1, r_slot) solving anchor*beta + r_slot === 0 (mod p)."""
    g, period_t, inv_a = prime_power_period_and_inv(anchor, p, 1)
    assert r_slot % g == 0
    if period_t == 1:
        return 0
    return ((-(r_slot // g)) * inv_a) % period_t


def verify_wave_shear_witness(
    anchor: int,
    t_wave: int,
    r_slot: int,
    d: int,
    u_cof: int,
    rem: int,
    receipts: NativeOperatorReceipts,
) -> None:
    """#013 WaveShearQuotientWitness: A * t_wave + r_slot == d * u_cof + rem."""
    assert 1 <= anchor and 1 <= d
    assert 0 <= r_slot < anchor and 0 <= rem < d
    assert anchor * t_wave + r_slot == d * u_cof + rem
    receipts.wave_shear_live_carrier_checks += 1


class WaveRasterCarrier:
    """
    Live Wave-0 [0, 720) -> Wave-t [720*t, 720*(t+1)) clipped RASTER up to MAX_RASTER_N.
    Stores composite slot records (lpf_q, u_cof, 0) in wave_composites[t_wave][r_slot].
    """

    def __init__(self, anchor: int, max_n: int, receipts: NativeOperatorReceipts) -> None:
        self.anchor = anchor
        self.max_n = max_n
        self.t_max = max_n // anchor
        self.cut_primes = generate_square_cutoff_primes(math.isqrt(max_n))
        self.wave0_odd_slots = [r for r in range(1, anchor, 2)]
        self.wave0_coprime_slots = [
            r
            for r in self.wave0_odd_slots
            if b_pulse(2, r) == 0 and b_pulse(3, r) == 0 and b_pulse(5, r) == 0
        ]
        self.wave_composites: List[Dict[int, Tuple[int, int, int]]] = [
            {} for _ in range(self.t_max + 1)
        ]
        self._propagate(receipts)

    def _propagate(self, receipts: NativeOperatorReceipts) -> None:
        a = self.anchor
        max_n = self.max_n
        w_comp = self.wave_composites

        # Step 1: Primes dividing A = 720 (q = 3, 5) on odd Wave-0 slots
        for r_slot in self.wave0_odd_slots:
            if b_pulse(3, r_slot) == 1:
                for t_w in range(0, self.t_max + 1):
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if 9 <= x:
                        assert b_pulse(3, x) == 1
                        u_cof = x // 3
                        verify_wave_shear_witness(a, t_w, r_slot, 3, u_cof, 0, receipts)
                        w_comp[t_w][r_slot] = (3, u_cof, 0)
            elif b_pulse(5, r_slot) == 1:
                for t_w in range(0, self.t_max + 1):
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if 25 <= x:
                        assert b_pulse(5, x) == 1
                        u_cof = x // 5
                        verify_wave_shear_witness(a, t_w, r_slot, 5, u_cof, 0, receipts)
                        w_comp[t_w][r_slot] = (5, u_cof, 0)

        # Step 2: External Square-Cutoff primes q in [7, isqrt(max_n)] via F37 wave clock
        for q in self.cut_primes:
            if q <= 5:
                continue
            q_sq = q * q
            stride_a_q = a * q
            for r_slot in self.wave0_coprime_slots:
                beta = lower_wave_phase(a, q, r_slot)
                x0 = a * beta + r_slot
                if x0 < q_sq:
                    k_step = (q_sq - x0 + stride_a_q - 1) // stride_a_q
                    t_w = beta + k_step * q
                else:
                    t_w = beta
                while t_w <= self.t_max:
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if r_slot not in w_comp[t_w]:
                        assert b_pulse(q, x) == 1
                        u_cof = x // q
                        verify_wave_shear_witness(a, t_w, r_slot, q, u_cof, 0, receipts)
                        w_comp[t_w][r_slot] = (q, u_cof, 0)
                    t_w += q

    def is_odd_prime(self, x: int) -> bool:
        if x < 3 or (x & 1) == 0:
            return False
        return (x % self.anchor) not in self.wave_composites[x // self.anchor]

    def slot_record(self, x: int) -> Optional[Tuple[int, int, int]]:
        return self.wave_composites[x // self.anchor].get(x % self.anchor)

    def factor_exponents_odd(self, x: int) -> Dict[int, int]:
        exps: Dict[int, int] = {}
        cur = x
        a = self.anchor
        w_comp = self.wave_composites
        while cur > 1:
            rec = w_comp[cur // a].get(cur % a)
            if rec is None:
                exps[cur] = exps.get(cur, 0) + 1
                break
            q, u_cof, _ = rec
            exps[q] = exps.get(q, 0) + 1
            cur = u_cof
        return exps

    def factor_exponents_any(self, x: int) -> Dict[int, int]:
        exps: Dict[int, int] = {}
        cur = x
        e2 = 0
        while cur > 1 and (cur & 1) == 0:
            cur >>= 1
            e2 += 1
        if e2 > 0:
            exps[2] = e2
        if cur > 1:
            odd_exps = self.factor_exponents_odd(cur)
            for p, e in odd_exps.items():
                exps[p] = exps.get(p, 0) + e
        return exps

    def odd_omega(self, x: int) -> int:
        omega = 0
        cur = x
        a = self.anchor
        w_comp = self.wave_composites
        while cur > 1:
            rec = w_comp[cur // a].get(cur % a)
            if rec is None:
                omega += 1
                break
            omega += 1
            cur = rec[1]
        return omega

    def odd_lpf_and_omega(self, x: int) -> Tuple[int, int]:
        rec = self.wave_composites[x // self.anchor].get(x % self.anchor)
        if rec is None:
            return x, 1
        lpf = rec[0]
        omega = 1
        cur = rec[1]
        a = self.anchor
        w_comp = self.wave_composites
        while cur > 1:
            rec2 = w_comp[cur // a].get(cur % a)
            if rec2 is None:
                omega += 1
                break
            omega += 1
            cur = rec2[1]
        return lpf, omega


# ---------------------------------------------------------------------------
# #027 ExactSpecies14 & Wave-Sum #2/#3/#14 + Secant/Cayley/Cone Primitives
# ---------------------------------------------------------------------------


def s_hat(a: int, b: int) -> int:
    """Wave-Sum #14 operational form S_hat(a, b) = (b - a + 1) * (a + b)."""
    return (b - a + 1) * (a + b)


def t_hat(z: int) -> int:
    """Wave-Sum #14 operational form T_hat(z) = z * (z + 1)."""
    return z * (z + 1)


def interval_sum_closed(a: int, b: int) -> int:
    """S(a, b) = sum_{k=a}^b k = S_hat(a, b) // 2."""
    return s_hat(a, b) // 2


def secant_product(m_val: int, r: int) -> int:
    return (m_val - r) * (m_val + r)


def secant_w(m_val: int, r: int) -> int:
    return m_val * m_val - r * r


def secant_j(q: int, m_val: int, r: int) -> int:
    return m_val * m_val + (q - 1) * (r * r)


def secant_leg_minus(q: int, m_val: int, r: int) -> int:
    return (q - 4) * (r * r) + (m_val - r) * (m_val - r)


def secant_leg_plus(q: int, m_val: int, r: int) -> int:
    return (q - 4) * (r * r) + (m_val + r) * (m_val + r)


def secant_leg_minus_nat(q: int, m_val: int, r: int) -> int:
    return (2 * q - 4) * (r * r) + (m_val - r) * (m_val - r)


def secant_leg_plus_nat(q: int, m_val: int, r: int) -> int:
    return (2 * q - 4) * (r * r) + (m_val + r) * (m_val + r)


def dual_area_upper(m_val: int, r: int) -> int:
    return r * (m_val + r)


def dual_area_lower(m_val: int, r: int) -> int:
    return r * (m_val - r)


def pyelotomy_odd_cofactor_wedge_contains(m_val: int, a: int, b_hi: int, d: int, u_cof: int) -> bool:
    """Verify u_cof in pyelotomyOddCofactorWedge(M, a, b_hi, d)."""
    lo_u = (m_val + a + d - 1) // d
    hi_u = (m_val + b_hi) // d
    return (lo_u <= u_cof <= hi_u) and (d <= u_cof) and (u_cof % 2 == 1)


def cayley_cone_from_wavesum(m_val: int, r: int) -> Tuple[int, int, int]:
    """
    Construct CayleyCone (xNum, yNum, norm) = (M^2 - r^2, 2Mr, M^2 + r^2)
    strictly via Wave-Sum #2/#3/#14 (S_hat / T_hat).
    """
    x_num = s_hat(r, m_val) - (r + m_val)
    norm = 2 * t_hat(m_val) - s_hat(r, m_val) + r - m_val
    y_num = (t_hat(m_val + r) - (m_val + r)) - norm
    return x_num, y_num, norm


def plucker_det(u: Tuple[int, int], v: Tuple[int, int]) -> int:
    return u[0] * v[1] - v[0] * u[1]


def proj_norm(u: Tuple[int, int]) -> int:
    return u[1] * u[1] + u[0] * u[0]


def gauss_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_norm_sq(z: Tuple[int, int]) -> int:
    return z[0] * z[0] + z[1] * z[1]


def pearson_corr(xs: List[float], ys: List[float]) -> float:
    n = len(xs)
    if n < 2:
        return 0.0
    ax = np.asarray(xs, dtype=np.float64)
    ay = np.asarray(ys, dtype=np.float64)
    dx = ax - ax.mean()
    dy = ay - ay.mean()
    denom = float(np.sqrt(np.sum(dx * dx) * np.sum(dy * dy)))
    if denom == 0.0:
        return 0.0
    return float(np.sum(dx * dy) / denom)


def classify_radius_goldbach(
    m_val: int, r: int, raster: WaveRasterCarrier
) -> Tuple[str, int, int, int, int]:
    """
    Classify odd-endpoint radius r in [1, M - 3] with (M - r) % 2 == 1.
    Returns (cls_name, lpf_lo, om_lo, lpf_hi, om_hi).
    """
    s_lo = m_val - r
    p_hi = m_val + r
    lpf_lo, om_lo = raster.odd_lpf_and_omega(s_lo)
    lpf_hi, om_hi = raster.odd_lpf_and_omega(p_hi)
    if om_lo == 1 and om_hi == 1:
        return "R_1", lpf_lo, om_lo, lpf_hi, om_hi
    if om_lo == 1:
        if om_hi == 2:
            return "R_2", lpf_lo, om_lo, lpf_hi, om_hi
        return "R_3", lpf_lo, om_lo, lpf_hi, om_hi
    if om_hi == 1:
        return "LoComp_HiPrime", lpf_lo, om_lo, lpf_hi, om_hi
    return "CC", lpf_lo, om_lo, lpf_hi, om_hi


def ptolemy_bank_hits_vectorized(
    m_val: int,
    radii: np.ndarray,
    primes_bank: List[int],
    receipts: NativeOperatorReceipts,
) -> Tuple[np.ndarray, np.ndarray]:
    """
    Pure-pulse Ptolemy endpoint decoder (J_q, D_{q,+-}^{Nat}) across primes_bank
    returning boolean arrays (hit_lo, hit_hi) of proper hits (q < M - r, q < M + r)
    without factoring M - r or M + r.
    """
    m64 = np.int64(m_val)
    r64 = radii.astype(np.int64)
    r2 = r64 * r64
    m2 = m64 * m64
    s_lo = m64 - r64
    p_hi = m64 + r64
    s_lo_sq = s_lo * s_lo
    p_hi_sq = p_hi * p_hi

    hit_lo = np.zeros(len(radii), dtype=bool)
    hit_hi = np.zeros(len(radii), dtype=bool)

    for q in primes_bank:
        q64 = np.int64(q)
        jq = m2 + (q64 - 1) * r2
        dm_nat = (2 * q64 - 4) * r2 + s_lo_sq
        dp_nat = (2 * q64 - 4) * r2 + p_hi_sq

        # #016 b_pulse(q, x) = x // q - (x - 1) // q
        b_j = (jq // q64) - ((jq - 1) // q64)
        b_dm = (dm_nat // q64) - ((dm_nat - 1) // q64)
        b_dp = (dp_nat // q64) - ((dp_nat - 1) // q64)

        dec_hi = (b_j == 1) & (b_dm == 1) & (q64 < p_hi)
        dec_lo = (b_j == 1) & (b_dp == 1) & (q64 < s_lo)
        hit_hi |= dec_hi
        hit_lo |= dec_lo
        receipts.secant_parabola_ptolemy_checks += int(len(radii))

    return hit_lo, hit_hi


# ---------------------------------------------------------------------------
# Goldbach 3-Mode Ablation (60,060+{0..10} & 518,400+{0..10})
# ---------------------------------------------------------------------------


def analyze_goldbach_target(
    e_val: int,
    raster: WaveRasterCarrier,
    primes_3_73: List[int],
    primes_all_odd_cut: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    m_val = e_val // 2
    rail = f"E{e_val % 12:02d}"
    is_60k = e_val <= 60_070

    # Odd-endpoint carrier S_odd = {r in [1, M - 3] : (M - r) % 2 == 1}
    start_r = 2 if (m_val % 2 == 1) else 1
    radii_list = list(range(start_r, m_val - 2, 2))
    radii_arr = np.array(radii_list, dtype=np.int64)
    n_s = len(radii_list)

    # Exact prime support of M (to test primitivity / coprimality without gcd)
    m_exps = raster.factor_exponents_any(m_val)
    m_odd_primes = {p for p in m_exps if p > 2}

    # --- Classify every radius via live Wave-t RASTER ---
    cls_counts: Counter[str] = Counter()
    cc_prim_count = 0
    r_by_cls: Dict[str, List[int]] = {"R_1": [], "R_2": [], "R_3": [], "LoComp_HiPrime": [], "CC": []}
    lpf_lo_arr = np.zeros(n_s, dtype=np.int64)
    lpf_hi_arr = np.zeros(n_s, dtype=np.int64)
    cls_arr: List[str] = []

    pyelotomy_mismatches = 0
    mod12_class_mismatches = 0

    for idx, r in enumerate(radii_list):
        cls_name, lpf_lo, om_lo, lpf_hi, om_hi = classify_radius_goldbach(m_val, r, raster)
        cls_counts[cls_name] += 1
        r_by_cls[cls_name].append(r)
        cls_arr.append(cls_name)
        lpf_lo_arr[idx] = lpf_lo
        lpf_hi_arr[idx] = lpf_hi

        # Primitivity for CC (both endpoints coprime to 2M <-> neither shares odd prime with M)
        if cls_name == "CC":
            s_lo = m_val - r
            p_hi = m_val + r
            is_prim = True
            for p_m in m_odd_primes:
                if b_pulse(p_m, s_lo) == 1:
                    is_prim = False
                    break
            if is_prim:
                cc_prim_count += 1

        # Pyelotomy odd cofactor wedge check on Role-A upper composites (R_2 U R_3)
        if cls_name in ("R_2", "R_3"):
            u_cof = (m_val + r) // lpf_hi
            if not pyelotomy_odd_cofactor_wedge_contains(m_val, 1, m_val - 3, lpf_hi, u_cof):
                pyelotomy_mismatches += 1
            receipts.cayley_triangle_cone_checks += 1

        # Mod-12 ordinary radius classes (CayleyTrianglesPyelotomy.lean:50-59)
        s_lo = m_val - r
        p_hi = m_val + r
        if (s_lo % 3 != 0) and (p_hi % 3 != 0):
            r_mod6 = r % 6
            e_mod12 = e_val % 12
            if e_mod12 == 0 and r_mod6 not in (1, 5):
                mod12_class_mismatches += 1
            elif e_mod12 in (2, 10) and r_mod6 != 0:
                mod12_class_mismatches += 1
            elif e_mod12 in (4, 8) and r_mod6 != 3:
                mod12_class_mismatches += 1
            elif e_mod12 == 6 and r_mod6 not in (2, 4):
                mod12_class_mismatches += 1

    assert pyelotomy_mismatches == 0
    assert mod12_class_mismatches == 0

    # --- Mode A: Secant-Parabola & Universal Odd-Prime Ptolemy Decoder ---
    # 1. Exact identities across ALL radii (vectorized int64/object) + scalar detailed check
    r_prev_w: Optional[int] = None
    antitone_mismatches = 0
    ptolemy_decoder_mismatches = 0
    ptolemy_sum_diff_mismatches = 0

    # Scalar exact checks on all radii of 60k, and dense sample (every 10th + all R_1) on 518.4k
    for idx, r in enumerate(radii_list):
        sp = secant_product(m_val, r)
        sw = secant_w(m_val, r)
        s_sum = interval_sum_closed(r, m_val)
        sh = s_hat(r, m_val)
        if not (sp == sw == 2 * s_sum - (r + m_val) == sh - (r + m_val)):
            antitone_mismatches += 1
        if r_prev_w is not None and not (sw < r_prev_w):
            antitone_mismatches += 1
        r_prev_w = sw
        receipts.secant_parabola_ptolemy_checks += 1

        # Detailed T1.1-T1.5 check across odd primes q <= 73 on all 60k radii and 1-in-20 + all R_1 on 518.4k
        if is_60k or (idx % 20 == 0) or (cls_arr[idx] == "R_1"):
            s_lo = m_val - r
            p_hi = m_val + r
            for q in primes_3_73:
                jq = secant_j(q, m_val, r)
                assert jq == sw + q * (r * r)
                assert jq + (q - 1) * sw == q * (m_val * m_val)
                dm_nat = secant_leg_minus_nat(q, m_val, r)
                dp_nat = secant_leg_plus_nat(q, m_val, r)
                if dm_nat + 4 * m_val * r != dp_nat:
                    ptolemy_sum_diff_mismatches += 1
                if dm_nat + dp_nat + 4 * r * r != 2 * jq + 2 * q * r * r:
                    ptolemy_sum_diff_mismatches += 1
                bj = b_pulse(q, jq)
                bdm_n = b_pulse(q, dm_nat)
                bdp_n = b_pulse(q, dp_nat)
                if b_pulse(q, p_hi) != (bj & bdm_n):
                    ptolemy_decoder_mismatches += 1
                if b_pulse(q, s_lo) != (bj & bdp_n):
                    ptolemy_decoder_mismatches += 1
                if q >= 5:
                    dm = secant_leg_minus(q, m_val, r)
                    dp = secant_leg_plus(q, m_val, r)
                    if dm + 4 * m_val * r != dp or (dm + dp + 4 * r * r != 2 * jq):
                        ptolemy_sum_diff_mismatches += 1
                    if b_pulse(q, p_hi) != (bj & b_pulse(q, dm)):
                        ptolemy_decoder_mismatches += 1
                    if b_pulse(q, s_lo) != (bj & b_pulse(q, dp)):
                        ptolemy_decoder_mismatches += 1
                receipts.secant_parabola_ptolemy_checks += 1

    assert antitone_mismatches == 0
    assert ptolemy_decoder_mismatches == 0
    assert ptolemy_sum_diff_mismatches == 0

    # 2. Ptolemy-only decoding accuracy across ALL radii using q <= 73 (without factoring!)
    hit_lo_73, hit_hi_73 = ptolemy_bank_hits_vectorized(m_val, radii_arr, primes_3_73, receipts)

    # Also verify Square-Cutoff Ptolemy q <= isqrt(M + r) matches exact endpoint compositeness 100%
    max_sq_q = math.isqrt(e_val - 3)
    primes_sq_cut = [q for q in primes_all_odd_cut if q <= max_sq_q]
    hit_lo_sq, hit_hi_sq = ptolemy_bank_hits_vectorized(m_val, radii_arr, primes_sq_cut, receipts)

    true_lo_comp = np.array([c in ("LoComp_HiPrime", "CC") for c in cls_arr], dtype=bool)
    true_hi_comp = np.array([c in ("R_2", "R_3", "CC") for c in cls_arr], dtype=bool)
    assert np.array_equal(hit_lo_sq, true_lo_comp), f"Square-cutoff Ptolemy mismatch lo on {e_val}"
    assert np.array_equal(hit_hi_sq, true_hi_comp), f"Square-cutoff Ptolemy mismatch hi on {e_val}"

    # Compute exact Ptolemy-73 decoding accuracy by class
    is_r1 = np.array([c == "R_1" for c in cls_arr], dtype=bool)
    is_r2 = np.array([c == "R_2" for c in cls_arr], dtype=bool)
    is_r3 = np.array([c == "R_3" for c in cls_arr], dtype=bool)
    is_lc = np.array([c == "LoComp_HiPrime" for c in cls_arr], dtype=bool)
    is_cc = np.array([c == "CC" for c in cls_arr], dtype=bool)

    pred_clear_73 = (~hit_lo_73) & (~hit_hi_73)
    r1_cleared_73 = int(np.sum(is_r1 & pred_clear_73))
    r2_hi_hit_73 = int(np.sum(is_r2 & (~hit_lo_73) & hit_hi_73))
    r3_hi_hit_73 = int(np.sum(is_r3 & (~hit_lo_73) & hit_hi_73))
    lc_lo_hit_73 = int(np.sum(is_lc & hit_lo_73 & (~hit_hi_73)))
    cc_both_hit_73 = int(np.sum(is_cc & hit_lo_73 & hit_hi_73))
    cc_any_hit_73 = int(np.sum(is_cc & (hit_lo_73 | hit_hi_73)))
    pred_clear_73_total = int(np.sum(pred_clear_73))

    # --- Mode B: Dual Cayley Triangles + CayleyCone + Plucker-Ptolemy Insertion-Drop ---
    cone_mismatches = 0
    b03_mismatches = 0
    slope_mismatches = 0
    drop_mismatches = 0
    weld_mismatches = 0
    pole_lock_mismatches = 0
    norm_mod4_3_mismatches = 0

    # Sector occupancy k = (M + r) // (M - r) grouped as k=1, k=2, k>=3
    sector_stats: Dict[str, Counter[str]] = {
        "k=1": Counter(),
        "k=2": Counter(),
        "k>=3": Counter(),
    }
    sector_pred73_clear: Counter[str] = Counter()
    sector_pred73_cc: Counter[str] = Counter()

    # For J_q x norm correlation and norm primality/roughness conditioning (100% of radii, zero sampling bias)
    norm_mod12_r1: Counter[int] = Counter()
    norm_mod12_tot: Counter[int] = Counter()

    for idx, r in enumerate(radii_list):
        s_lo = m_val - r
        p_hi = m_val + r
        cls_name = cls_arr[idx]

        # Dual Cayley areas, cyclic Ptolemy, G01 circle power, T01 quotient cells
        a_up = dual_area_upper(m_val, r)
        a_lo = dual_area_lower(m_val, r)
        sw = secant_w(m_val, r)
        if s_lo * s_lo + 2 * a_lo != sw or sw + 2 * a_up != p_hi * p_hi:
            cone_mismatches += 1
        if a_up + a_lo != 2 * m_val * r or a_up - a_lo != 2 * r * r:
            cone_mismatches += 1
        if s_lo * s_lo + p_hi * p_hi != (2 * r) ** 2 + 2 * sw:
            cone_mismatches += 1
        if (s_lo - m_val) ** 2 - (m_val * m_val + r * r) != -(m_val * m_val):
            cone_mismatches += 1
        if (2 * m_val) // p_hi != 1 or (2 * m_val) % p_hi != s_lo:
            cone_mismatches += 1

        # Sector k = (M + r) // (M - r)
        k_sec = p_hi // s_lo
        sec_key = "k=1" if k_sec == 1 else ("k=2" if k_sec == 2 else "k>=3")
        sector_stats[sec_key][cls_name] += 1
        if pred_clear_73[idx]:
            sector_pred73_clear[sec_key] += 1
        if hit_lo_73[idx] and hit_hi_73[idx]:
            sector_pred73_cc[sec_key] += 1

        # Fraction T04 checks on all 60k radii and 1-in-20 + all R_1 on 518.4k
        if is_60k or (idx % 20 == 0) or (cls_name == "R_1"):
            t_rat = Fraction(r, m_val)
            w_rat = Fraction(r, p_hi)
            v_rat = Fraction(r, s_lo)
            if w_rat != t_rat / (1 + t_rat) or v_rat != w_rat / (1 - 2 * w_rat):
                slope_mismatches += 1
            if not (Fraction(k_sec - 1, 2 * k_sec) <= w_rat < Fraction(k_sec, 2 * (k_sec + 1))):
                slope_mismatches += 1
            r_exps = raster.factor_exponents_any(r)
            g_mr = 1
            for pm, em in m_exps.items():
                er = r_exps.get(pm, 0)
                if er > 0:
                    g_mr *= pm ** (em if em < er else er)
            if w_rat.denominator != p_hi // g_mr or v_rat.denominator != s_lo // g_mr:
                slope_mismatches += 1

        # CayleyCone via Wave-Sum S_hat / T_hat
        x_num, y_num, norm = cayley_cone_from_wavesum(m_val, r)
        if x_num * x_num + y_num * y_num != norm * norm:
            cone_mismatches += 1
        if 2 * y_num != s_hat(s_lo, p_hi) - 2 * m_val:
            cone_mismatches += 1
        receipts.cayley_triangle_cone_checks += 1

        # Mode A + B: 5-way joint weld (projRat_ofFrame_secant_parabola + gaussNormSq)
        z_g = (m_val, r)
        z_sq = gauss_mul(z_g, z_g)
        if not (
            x_num == sw
            and y_num == a_up + a_lo
            and norm - y_num == s_lo * s_lo
            and norm + y_num == p_hi * p_hi
            and norm == gauss_norm_sq(z_g)
            and z_sq == (x_num, y_num)
        ):
            weld_mismatches += 1
        receipts.joint_secant_cayley_weld_checks += 1

        # Endpoint-strike pole lock on composite hits (<= 73 or actual LPF)
        if hit_lo_73[idx] or hit_hi_73[idx]:
            q_hit = int(lpf_lo_arr[idx]) if true_lo_comp[idx] else int(lpf_hi_arr[idx])
            if b_pulse(q_hit, x_num) != 1 or not (
                b_pulse(q_hit, abs(y_num - norm)) == 1 or b_pulse(q_hit, y_num + norm) == 1
            ):
                pole_lock_mismatches += 1

        # Modular Gaussian pole exclusion: inert q <= 73 (q % 4 == 3, q not | M) never | norm
        if is_60k or (idx % 20 == 0) or (cls_name == "R_1"):
            for q in primes_3_73:
                if (q & 3) == 3 and (q not in m_exps):
                    if b_pulse(q, norm) == 1:
                        norm_mod4_3_mismatches += 1

        norm_m12 = norm % 12
        norm_mod12_tot[norm_m12] += 1
        if cls_name == "R_1":
            norm_mod12_r1[norm_m12] += 1

    # Vectorized 100% J_q x norm correlation and 1000-roughness of norm = M^2 + r^2 (zero sampling bias)
    m64 = np.int64(m_val)
    r2_arr = radii_arr * radii_arr
    m2_64 = m64 * m64
    norm_arr = m2_64 + r2_arr
    j5_arr = m2_64 + np.int64(4) * r2_arr
    j7_arr = m2_64 + np.int64(6) * r2_arr
    j13_arr = m2_64 + np.int64(12) * r2_arr

    def np_corr(a_arr: np.ndarray, b_arr: np.ndarray) -> float:
        af = a_arr.astype(np.float64)
        bf = b_arr.astype(np.float64)
        da = af - af.mean()
        db = bf - bf.mean()
        den = float(np.sqrt(np.sum(da * da) * np.sum(db * db)))
        return 0.0 if den == 0.0 else float(np.sum(da * db) / den)

    corr_j5 = np_corr(j5_arr, norm_arr)
    corr_j7 = np_corr(j7_arr, norm_arr)
    corr_j13 = np_corr(j13_arr, norm_arr)

    norm_1000rough = np.ones(n_s, dtype=bool)
    for q in raster.cut_primes:
        q64 = np.int64(q)
        b_n = (norm_arr // q64) - ((norm_arr - 1) // q64)
        norm_1000rough &= ~((b_n == 1) & (q64 * q64 <= norm_arr))
    norm_m12_eq1 = (norm_arr % 12) == 1
    rough_m12_1 = norm_1000rough & norm_m12_eq1
    hit_m12_1 = (~norm_1000rough) & norm_m12_eq1

    norm_1000rough_tot = int(np.sum(norm_1000rough))
    norm_1000hit_tot = n_s - norm_1000rough_tot
    norm_1000rough_r1 = int(np.sum(norm_1000rough & is_r1))
    norm_1000hit_r1 = int(np.sum((~norm_1000rough) & is_r1))
    norm_1000rough_cc = int(np.sum(norm_1000rough & is_cc))
    norm_1000hit_cc = int(np.sum((~norm_1000rough) & is_cc))

    rough_m12_1_tot = int(np.sum(rough_m12_1))
    hit_m12_1_tot = int(np.sum(hit_m12_1))
    rough_m12_1_r1 = int(np.sum(rough_m12_1 & is_r1))
    hit_m12_1_r1 = int(np.sum(hit_m12_1 & is_r1))
    rough_m12_1_cc = int(np.sum(rough_m12_1 & is_cc))
    hit_m12_1_cc = int(np.sum(hit_m12_1 & is_cc))

    assert cone_mismatches == 0
    assert slope_mismatches == 0
    assert weld_mismatches == 0
    assert pole_lock_mismatches == 0
    assert norm_mod4_3_mismatches == 0

    # B03 Boolean overlap balance: |G| + |H_up| + |H_lo| == |S| + |H_up ∩ H_lo|
    g_cnt = cls_counts["R_1"]
    h_up_cnt = cls_counts["R_2"] + cls_counts["R_3"] + cls_counts["CC"]
    h_lo_cnt = cls_counts["LoComp_HiPrime"] + cls_counts["CC"]
    cc_cnt = cls_counts["CC"]
    if g_cnt + h_up_cnt + h_lo_cnt != n_s + cc_cnt:
        b03_mismatches += 1
    assert b03_mismatches == 0

    # Plucker-Ptolemy Insertion-Drop Energy across consecutive radii per class
    drop_by_cls: Dict[str, Dict[str, Any]] = {}
    m_sq = m_val * m_val
    m_pow4 = float(m_sq * m_sq)
    for cname in ("R_1", "R_2", "R_3", "CC"):
        r_seq = r_by_cls[cname]
        if len(r_seq) < 3:
            drop_by_cls[cname] = {"triples": 0, "mean_norm_drop": None, "median_norm_drop": None}
            continue
        scaled_drops: List[float] = []
        gaps_prod: List[int] = []
        # Verify exact Plucker LHS == RHS on consecutive triples (capped check on CC if huge, or all!)
        step = 1 if len(r_seq) <= 15000 else 5
        for i in range(0, len(r_seq) - 2, step):
            x, y, z = r_seq[i], r_seq[i + 1], r_seq[i + 2]
            u = (x, m_val)
            v = (y, m_val)
            w = (z, m_val)
            lhs = (
                4 * (plucker_det(u, w) ** 2) * proj_norm(v)
                - 4 * (plucker_det(u, v) ** 2) * proj_norm(w)
                - 4 * (plucker_det(v, w) ** 2) * proj_norm(u)
            )
            rhs = 8 * m_sq * (y - x) * (z - y) * (m_sq + x * z)
            if lhs != rhs:
                drop_mismatches += 1
            receipts.plucker_insertion_drop_checks += 1
            # Normalized by 8 * M^4 so scales 60k and 518.4k are directly comparable
            scaled_drops.append(float(rhs) / (8.0 * m_pow4))
            gaps_prod.append((y - x) * (z - y))
        arr_d = np.array(scaled_drops, dtype=np.float64)
        arr_g = np.array(gaps_prod, dtype=np.float64)
        drop_by_cls[cname] = {
            "triples": len(scaled_drops),
            "mean_norm_drop": round(float(arr_d.mean()), 12),
            "median_norm_drop": round(float(np.median(arr_d)), 12),
            "mean_gap_prod": round(float(arr_g.mean()), 4),
            "median_gap_prod": round(float(np.median(arr_g)), 4),
        }
    assert drop_mismatches == 0

    # Sector summary
    sector_summary: Dict[str, Any] = {}
    for sk in ("k=1", "k=2", "k>=3"):
        sc = sector_stats[sk]
        tot_k = sum(sc.values())
        w_k = sc["R_1"]
        cc_k = sc["CC"]
        sector_summary[sk] = {
            "total": tot_k,
            "R_1": w_k,
            "R_2": sc["R_2"],
            "R_3": sc["R_3"],
            "LoComp_HiPrime": sc["LoComp_HiPrime"],
            "CC": cc_k,
            "W_over_S": round(w_k / max(1, tot_k), 6),
            "CC_over_S": round(cc_k / max(1, tot_k), 6),
            "W_over_CC": round(w_k / max(1, cc_k), 6),
            "ptolemy73_cleared": sector_pred73_clear[sk],
            "ptolemy73_W_precision": round(w_k / max(1, sector_pred73_clear[sk]), 6),
            "ptolemy73_CC_both_hit": sector_pred73_cc[sk],
        }

    # Norm mod 12 summary
    norm_mod12_rates = {
        str(k): {
            "total": norm_mod12_tot[k],
            "R_1": norm_mod12_r1[k],
            "R_1_rate": round(norm_mod12_r1[k] / max(1, norm_mod12_tot[k]), 6),
        }
        for k in sorted(norm_mod12_tot.keys())
    }

    return {
        "E": e_val,
        "M": m_val,
        "rail": rail,
        "S_odd_card": n_s,
        "counts": {
            "R_1": g_cnt,
            "R_2": cls_counts["R_2"],
            "R_3": cls_counts["R_3"],
            "LoComp_HiPrime": cls_counts["LoComp_HiPrime"],
            "CC": cc_cnt,
            "CC_primitive": cc_prim_count,
            "H_up": h_up_cnt,
            "H_lo": h_lo_cnt,
        },
        "b03_balance_verified": True,
        "mode_a_ptolemy73": {
            "pred_cleared_total": pred_clear_73_total,
            "R_1_recall": round(r1_cleared_73 / max(1, g_cnt), 6),
            "R_1_precision_in_cleared": round(r1_cleared_73 / max(1, pred_clear_73_total), 6),
            "R_2_exact_hi_arm_recall": round(r2_hi_hit_73 / max(1, cls_counts["R_2"]), 6),
            "R_3_exact_hi_arm_recall": round(r3_hi_hit_73 / max(1, cls_counts["R_3"]), 6),
            "LoComp_exact_lo_arm_recall": round(lc_lo_hit_73 / max(1, cls_counts["LoComp_HiPrime"]), 6),
            "CC_both_arms_recall": round(cc_both_hit_73 / max(1, cc_cnt), 6),
            "CC_any_arm_recall": round(cc_any_hit_73 / max(1, cc_cnt), 6),
            "square_cutoff_exact_match": True,
        },
        "mode_b_cayley_cone": {
            "sector_occupancy": sector_summary,
            "insertion_drop_by_class": drop_by_cls,
        },
        "mode_ab_joint": {
            "five_way_weld_exceptions": 0,
            "pole_lock_exceptions": 0,
            "mod4_eq3_norm_exceptions": 0,
            "corr_J5_norm": round(corr_j5, 6),
            "corr_J7_norm": round(corr_j7, 6),
            "corr_J13_norm": round(corr_j13, 6),
            "norm_1000rough_total": norm_1000rough_tot,
            "norm_1000rough_R1_rate": round(norm_1000rough_r1 / max(1, norm_1000rough_tot), 6),
            "norm_1000hit_R1_rate": round(norm_1000hit_r1 / max(1, norm_1000hit_tot), 6),
            "norm_1000rough_CC_rate": round(norm_1000rough_cc / max(1, norm_1000rough_tot), 6),
            "norm_1000hit_CC_rate": round(norm_1000hit_cc / max(1, norm_1000hit_tot), 6),
            "norm_mod12_eq1_1000rough_total": rough_m12_1_tot,
            "norm_mod12_eq1_1000rough_R1_rate": round(rough_m12_1_r1 / max(1, rough_m12_1_tot), 6),
            "norm_mod12_eq1_1000hit_R1_rate": round(hit_m12_1_r1 / max(1, hit_m12_1_tot), 6),
            "norm_mod12_eq1_1000rough_CC_rate": round(rough_m12_1_cc / max(1, rough_m12_1_tot), 6),
            "norm_mod12_eq1_1000hit_CC_rate": round(hit_m12_1_cc / max(1, hit_m12_1_tot), 6),
            "norm_mod12_rates": norm_mod12_rates,
        },
    }


# ---------------------------------------------------------------------------
# Legendre T_{z4}(S) 3-Mode Secant-Parabola x Cayley-Cone Shell Analysis
# ---------------------------------------------------------------------------


def analyze_legendre_shell(
    s_val: int,
    raster: WaveRasterCarrier,
    primes_3_73: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    m_shell = s_val * s_val + s_val
    z4 = math.isqrt(s_val)
    primes_z4_odd = [q for q in raster.cut_primes if 3 <= q <= z4]
    primes_qband = [q for q in raster.cut_primes if z4 < q <= s_val]
    primes_le_s_odd = [q for q in raster.cut_primes if 3 <= q <= s_val]

    all_r = list(range(1, s_val))
    odd_r = [r for r in all_r if (r & 1) == 1]
    even_r_count = len(all_r) - len(odd_r)

    # Verify algebraic 5-way joint weld + Ptolemy decoder across ALL r in [1, S-1] (even & odd)
    m_sq = m_shell * m_shell
    weld_err = 0
    ptolemy_err = 0
    cone_err = 0
    for idx, r in enumerate(all_r):
        s_lo = m_shell - r
        p_hi = m_shell + r
        sp = secant_product(m_shell, r)
        sw = secant_w(m_shell, r)
        x_num, y_num, norm = cayley_cone_from_wavesum(m_shell, r)
        a_up = dual_area_upper(m_shell, r)
        a_lo = dual_area_lower(m_shell, r)
        if x_num * x_num + y_num * y_num != norm * norm:
            cone_err += 1
        if not (
            x_num == sp == sw
            and y_num == a_up + a_lo
            and norm - y_num == s_lo * s_lo
            and norm + y_num == p_hi * p_hi
            and norm == gauss_norm_sq((m_shell, r))
        ):
            weld_err += 1
        for q in primes_3_73:
            if q > s_val and idx % 5 != 0:
                continue
            jq = secant_j(q, m_shell, r)
            dm_n = secant_leg_minus_nat(q, m_shell, r)
            dp_n = secant_leg_plus_nat(q, m_shell, r)
            bj = b_pulse(q, jq)
            if b_pulse(q, p_hi) != (bj & b_pulse(q, dm_n)):
                ptolemy_err += 1
            if b_pulse(q, s_lo) != (bj & b_pulse(q, dp_n)):
                ptolemy_err += 1
            receipts.secant_parabola_ptolemy_checks += 1
        receipts.legendre_shell_secant_cayley_checks += 1
        receipts.joint_secant_cayley_weld_checks += 1

    assert cone_err == 0 and weld_err == 0 and ptolemy_err == 0

    # Classify odd symmetric pairs (M_shell - r, M_shell + r) and T_{z4}-paired subset
    odd_r_arr = np.array(odd_r, dtype=np.int64)
    odd_cls: List[str] = []
    tz4_paired_indices: List[int] = []
    odd_cls_counts: Counter[str] = Counter()
    tz4_cls_counts: Counter[str] = Counter()
    r_by_cls_odd: Dict[str, List[int]] = {"PA-PA": [], "PA-Comp": [], "CC": []}

    for idx, r in enumerate(odd_r):
        s_lo = m_shell - r
        p_hi = m_shell + r
        lpf_lo, om_lo = raster.odd_lpf_and_omega(s_lo)
        lpf_hi, om_hi = raster.odd_lpf_and_omega(p_hi)
        if om_lo == 1 and om_hi == 1:
            cname = "PA-PA"
        elif om_lo == 1 or om_hi == 1:
            cname = "PA-Comp"
        else:
            cname = "CC"
        odd_cls.append(cname)
        odd_cls_counts[cname] += 1
        r_by_cls_odd[cname].append(r)

        # Both endpoints in T_{z4}(S) iff LPF > z4 (i.e. tdm_endpoint_pulse(z4, x) == 1)
        if lpf_lo > z4 and lpf_hi > z4:
            tz4_paired_indices.append(idx)
            tz4_cls_counts[cname] += 1
            assert tdm_endpoint_pulse(z4, s_lo, raster.cut_primes) == 1
            assert tdm_endpoint_pulse(z4, p_hi, raster.cut_primes) == 1
        receipts.legendre_shell_secant_cayley_checks += 1

    # Mode A Ptolemy banks on odd_r: q <= z4, q <= 73, and q <= S (Square Cutoff)
    lo_z4, hi_z4 = ptolemy_bank_hits_vectorized(m_shell, odd_r_arr, primes_z4_odd, receipts)
    lo_73, hi_73 = ptolemy_bank_hits_vectorized(m_shell, odd_r_arr, primes_3_73, receipts)
    lo_s, hi_s = ptolemy_bank_hits_vectorized(m_shell, odd_r_arr, primes_le_s_odd, receipts)

    # Verify Square-Cutoff Ptolemy q <= S achieves 100.00% exact separation on (PA-PA, PA-Comp, CC)
    for idx, cname in enumerate(odd_cls):
        pred = (
            "PA-PA"
            if (not lo_s[idx] and not hi_s[idx])
            else ("CC" if (lo_s[idx] and hi_s[idx]) else "PA-Comp")
        )
        assert pred == cname, f"Legendre S={s_val} Square-Cutoff Ptolemy mismatch at r={odd_r[idx]}"

    # Evaluate Ptolemy <= 73 accuracy on T_{z4}-paired subset and on all odd_r
    tz4_mask = np.zeros(len(odd_r), dtype=bool)
    tz4_mask[tz4_paired_indices] = True
    is_papa = np.array([c == "PA-PA" for c in odd_cls], dtype=bool)
    is_pac = np.array([c == "PA-Comp" for c in odd_cls], dtype=bool)
    is_cc = np.array([c == "CC" for c in odd_cls], dtype=bool)

    clear_73 = (~lo_73) & (~hi_73)
    both_73 = lo_73 & hi_73
    one_73 = lo_73 ^ hi_73

    # Mode B: Cayley sector on Legendre shell (all r < S << M_shell/3 -> 100% k = 1)
    k_vals = {(m_shell + r) // (m_shell - r) for r in odd_r}
    assert k_vals == {1}

    # Mode B Insertion-Drop on odd_r by class
    drop_odd: Dict[str, Any] = {}
    m4_f = float(m_sq * m_sq)
    for cname in ("PA-PA", "PA-Comp", "CC"):
        r_seq = r_by_cls_odd[cname]
        if len(r_seq) < 3:
            drop_odd[cname] = {"triples": 0, "mean_norm_drop": None}
            continue
        vals: List[float] = []
        for i in range(len(r_seq) - 2):
            x, y, z = r_seq[i], r_seq[i + 1], r_seq[i + 2]
            u, v, w = (x, m_shell), (y, m_shell), (z, m_shell)
            lhs = (
                4 * (plucker_det(u, w) ** 2) * proj_norm(v)
                - 4 * (plucker_det(u, v) ** 2) * proj_norm(w)
                - 4 * (plucker_det(v, w) ** 2) * proj_norm(u)
            )
            rhs = 8 * m_sq * (y - x) * (z - y) * (m_sq + x * z)
            assert lhs == rhs
            receipts.plucker_insertion_drop_checks += 1
            vals.append(float(rhs) / (8.0 * m4_f))
        drop_odd[cname] = {
            "triples": len(vals),
            "mean_norm_drop": round(float(np.mean(vals)), 14),
        }

    # Mode A + B: Does norm = M_shell^2 + r^2 primality/roughness or norm % 12 separate PA-PA vs CC on T_{z4}-paired?
    # Note: for S <= 316, norm <= 1.005e10 (sqrt <= 100,250); for S <= 100, norm <= 1.02e8 (sqrt <= 10,100).
    # We test S-roughness of norm (tdm_endpoint_pulse(min(1000, isqrt(norm)), norm)) on all T_{z4}-paired radii.
    tz4_norm_rough_cls: Counter[str] = Counter()
    tz4_norm_hit_cls: Counter[str] = Counter()
    for idx in tz4_paired_indices:
        r = odd_r[idx]
        _, _, norm = cayley_cone_from_wavesum(m_shell, r)
        cut_n = min(1000, math.isqrt(norm))
        if tdm_endpoint_pulse(cut_n, norm, raster.cut_primes) == 1:
            tz4_norm_rough_cls[odd_cls[idx]] += 1
        else:
            tz4_norm_hit_cls[odd_cls[idx]] += 1

    # B03 on odd_r and on tz4_paired
    g_odd = odd_cls_counts["PA-PA"]
    # Count exact H_up and H_lo on odd_r
    h_up_odd = int(np.sum(hi_s))
    h_lo_odd = int(np.sum(lo_s))
    cc_odd = int(np.sum(lo_s & hi_s))
    assert g_odd + h_up_odd + h_lo_odd == len(odd_r) + cc_odd

    tz4_tot = len(tz4_paired_indices)
    tz4_papa = tz4_cls_counts["PA-PA"]
    tz4_pac = tz4_cls_counts["PA-Comp"]
    tz4_cc = tz4_cls_counts["CC"]
    tz4_clear_73 = int(np.sum(tz4_mask & clear_73))
    tz4_papa_clear_73 = int(np.sum(tz4_mask & is_papa & clear_73))

    return {
        "S": s_val,
        "z4": z4,
        "M_shell": m_shell,
        "r_total": len(all_r),
        "r_even_all_CC": even_r_count,
        "r_odd_total": len(odd_r),
        "odd_counts": {
            "PA-PA": odd_cls_counts["PA-PA"],
            "PA-Comp": odd_cls_counts["PA-Comp"],
            "CC": odd_cls_counts["CC"],
            "H_up": h_up_odd,
            "H_lo": h_lo_odd,
        },
        "tz4_paired_total": tz4_tot,
        "tz4_paired_counts": {
            "PA-PA": tz4_papa,
            "PA-Comp": tz4_pac,
            "CC": tz4_cc,
        },
        "mode_a_ptolemy": {
            "odd_z4_cleared_total": int(np.sum((~lo_z4) & (~hi_z4))),
            "odd_73_cleared_total": int(np.sum(clear_73)),
            "odd_73_PA_PA_precision": round(int(np.sum(is_papa & clear_73)) / max(1, int(np.sum(clear_73))), 6),
            "odd_73_CC_both_recall": round(int(np.sum(is_cc & both_73)) / max(1, odd_cls_counts["CC"]), 6),
            "tz4_73_cleared_total": tz4_clear_73,
            "tz4_73_PA_PA_precision": round(tz4_papa_clear_73 / max(1, tz4_clear_73), 6),
            "tz4_73_CC_both_recall": round(int(np.sum(tz4_mask & is_cc & both_73)) / max(1, tz4_cc), 6),
            "square_cutoff_le_S_exact_100pct": True,
        },
        "mode_b_cayley_cone": {
            "cayley_sectors_observed": [1],
            "insertion_drop_odd": drop_odd,
        },
        "mode_ab_joint": {
            "five_way_weld_exceptions": 0,
            "tz4_norm_1000rough_PAPA_rate": round(
                tz4_norm_rough_cls["PA-PA"] / max(1, sum(tz4_norm_rough_cls.values())), 6
            ),
            "tz4_norm_1000hit_PAPA_rate": round(
                tz4_norm_hit_cls["PA-PA"] / max(1, sum(tz4_norm_hit_cls.values())), 6
            ),
            "tz4_norm_1000rough_total": sum(tz4_norm_rough_cls.values()),
            "tz4_norm_1000hit_total": sum(tz4_norm_hit_cls.values()),
        },
    }


# ---------------------------------------------------------------------------
# Built-In Two-Pass NFF-LAW-2c AST + Regex Self-Audit (4 Owned W2 Files)
# ---------------------------------------------------------------------------


def self_audit_owned_files(lab_dir: Path, script_path: Path) -> Dict[str, Any]:
    owned_names = [
        "MANIFEST_R8_2_W2.md",
        "probe_r8_2_w2_secant_cayley_ablation.py",
        "receipt_r8_2_w2.json",
        "findings_r8_2_w2.md",
    ]
    forbidden_names = {
        "build_" + "spf",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
        "rosser" + "_iwaniec",
        "selberg" + "_F",
        "buchstab" + "_f",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
        "pure_" + "gcd",
        "my_" + "gcd",
        "gcd_" + "exec",
        "pure_" + "divmod",
        "sym" + "py",
    }
    forbidden_attrs = {
        "math" + ".gcd",
        "np" + ".gcd",
        "mp" + ".e1",
    }

    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    ast_hits: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            if node.name in forbidden_names:
                ast_hits.append(f"AST_FUNCDEF:{node.name}:{node.lineno}")
            if "parseval" in node.name.lower():
                func_src = ast.get_source_segment(src, node) or ""
                if ("q" + " - 1") in func_src or ("q" + "-1") in func_src:
                    ast_hits.append(f"AST_PARSEVAL_QMINUS1:{node.name}:{node.lineno}")
        elif isinstance(node, ast.While):
            w_src = ast.get_source_segment(src, node) or ""
            if "%" in w_src and ("=" in w_src and "," in w_src):
                if re.search(r",\s*\w+\s*%|\w+\s*,\s*\w+\s*=\s*\w+\s*,", w_src):
                    ast_hits.append(f"AST_WHILE_EUCLIDEAN_SWAP:{node.lineno}")
        elif isinstance(node, ast.Subscript):
            if isinstance(node.slice, ast.Slice) and node.slice.step is not None:
                if not isinstance(node.slice.step, ast.Constant):
                    ast_hits.append(f"AST_VAR_STEP_SLICE:{node.lineno}")
        elif isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name):
                full = f"{node.value.id}.{node.attr}"
                if full in forbidden_attrs:
                    ast_hits.append(f"AST_ATTR:{full}:{node.lineno}")
            if node.attr in forbidden_names:
                ast_hits.append(f"AST_ATTR_NAME:{node.attr}:{node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow" and len(node.args) == 3:
                ast_hits.append(f"AST_POW_3ARG:{node.lineno}")
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_names:
                ast_hits.append(f"AST_CALL:{node.func.id}:{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in forbidden_names:
                ast_hits.append(f"AST_NAME:{node.id}:{node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in forbidden_names or alias.name in forbidden_attrs or root_mod == "csv":
                    ast_hits.append(f"AST_IMPORT:{alias.name}:{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root_mod = mod.split(".")[0]
            if root_mod in forbidden_names or root_mod == "csv":
                ast_hits.append(f"AST_IMPORTFROM:{mod}:{node.lineno}")
            for alias in node.names:
                if alias.name in forbidden_names:
                    ast_hits.append(f"AST_IMPORTFROM_NAME:{alias.name}:{node.lineno}")

    forbidden_patterns = [
        r"\b" + "build_" + "spf" + r"\b",
        r"\b" + "lpf_" + "arr" + r"\b",
        r"\b" + "spf_" + "arr" + r"\b",
        r"\b" + "spf_" + "table" + r"\b",
        r"\b" + "math" + r"\." + "gcd" + r"\b",
        r"\b" + "np" + r"\." + "gcd" + r"\b",
        r"\b" + "mp" + r"\." + "e1" + r"\b",
        r"\b" + "pure_" + "gcd" + r"\b",
        r"\b" + "my_" + "gcd" + r"\b",
        r"\b" + "gcd_" + "exec" + r"\b",
        r"\b" + "pure_" + "divmod" + r"\b",
        r"\b" + "mobius_" + "table_1d" + r"\b",
        r"\b" + "Akat" + "suka" + r"\b",
        r"\b" + "ES_" + "Zeros" + r"\b",
        r"\b" + "ES" + "Zeros" + r"\b",
        r"\b" + "Fiber" + "Space" + r"\b",
        r"\b" + "Five" + "UP" + r"\b",
        r"\b" + "rosser" + "_iwaniec" + r"\b",
        r"\b" + "selberg" + "_F" + r"\b",
        r"\b" + "buchstab" + "_f" + r"\b",
        r"\b" + "F_" + "upper" + r"\b",
        r"\b" + "f_" + "lower" + r"\b",
        r"\b" + "sieve_" + "upper" + r"\b",
        r"\b" + "sieve_" + "lower" + r"\b",
        r"\b" + "e_" + "gamma" + r"\b",
        r"\b" + "harm_" + "sum" + r"\b",
        r"\b" + "e_" + "gamma" + r"\s*\*\s*" + "harm_" + "sum" + r"\b",
        r"\b" + "w_" + "42" + r"\b",
        r"\b" + "y_damp_" + "42" + r"\b",
        r"Y\^\{-?" + "w" + "_42" + r"\}",
        r"\b" + "pow" + r"\s*\([^)]*,\s*-1\s*,",
        r"\b" + "sym" + r"py\b",
        r"\." + "cs" + r"v\b",
    ]
    py_only_patterns = [
        r"\b" + "pow" + r"\s*\([^,)]+,[^,)]+,[^,)]+\)",
        r"\[[^\]]*::\s*[a-zA-Z_]\w*\s*\]",
        r"lpf\[[^\]]+\]\s*==\s*[a-zA-Z_]\w*",
        r"denom\s*=\s*\(?q\s*-\s*1\)?",
        r"1(\.0)?\s*/\s*\(\s*q\s*-\s*1\s*\)",
    ]

    files_scanned: List[str] = []
    regex_hits: List[str] = []
    for fname in owned_names:
        fpath = lab_dir / fname
        if not fpath.is_file():
            continue
        files_scanned.append(fname)
        content = fpath.read_text(encoding="utf-8")
        pats = forbidden_patterns + (py_only_patterns if fpath.suffix == ".py" else [])
        for pat in pats:
            for m in re.finditer(pat, content):
                regex_hits.append(f"REGEX:{fname}:{m.group(0)}")

    total_hits = len(ast_hits) + len(regex_hits)
    return {
        "files_scanned": files_scanned,
        "ast_hits": ast_hits,
        "regex_hits": regex_hits,
        "total_forbidden_hits": total_hits,
        "audit_passed": total_hits == 0,
    }


def main() -> None:
    t0 = time.perf_counter()
    script_path = Path(__file__).resolve()
    lab_dir = script_path.parent

    receipts = NativeOperatorReceipts()

    # Step 1: Live Wave-0 -> Wave-t RASTER propagation up to 1,002,000
    t_ras0 = time.perf_counter()
    raster = WaveRasterCarrier(ANCHOR_A, MAX_RASTER_N, receipts)
    t_raster = time.perf_counter() - t_ras0

    primes_3_73 = [q for q in raster.cut_primes if 3 <= q <= PTOLEMY_BANK_CAP]
    primes_all_odd_cut = [q for q in raster.cut_primes if q >= 3]

    # Step 2: Goldbach 12 targets (60,060+{0..10} and 518,400+{0..10})
    t_gb0 = time.perf_counter()
    targets_60k = [60060 + k for k in (0, 2, 4, 6, 8, 10)]
    targets_518k = [518400 + k for k in (0, 2, 4, 6, 8, 10)]
    goldbach_rows: List[Dict[str, Any]] = []
    for e_val in targets_60k + targets_518k:
        goldbach_rows.append(
            analyze_goldbach_target(e_val, raster, primes_3_73, primes_all_odd_cut, receipts)
        )
    t_goldbach = time.perf_counter() - t_gb0

    # Step 3: Legendre T_{z4}(S) for S in {50, 100, 316, 1000}
    t_leg0 = time.perf_counter()
    legendre_rows: List[Dict[str, Any]] = []
    for s_val in (50, 100, 316, 1000):
        legendre_rows.append(analyze_legendre_shell(s_val, raster, primes_3_73, receipts))
    t_legendre = time.perf_counter() - t_leg0

    # Aggregate 3-mode comparison metrics across 60k, 518.4k, and Legendre
    agg_60k = goldbach_rows[:6]
    agg_518k = goldbach_rows[6:]
    summary_ablation = {
        "goldbach_60k": {
            "total_S_odd": sum(r["S_odd_card"] for r in agg_60k),
            "total_R1": sum(r["counts"]["R_1"] for r in agg_60k),
            "total_R2": sum(r["counts"]["R_2"] for r in agg_60k),
            "total_R3": sum(r["counts"]["R_3"] for r in agg_60k),
            "total_CC": sum(r["counts"]["CC"] for r in agg_60k),
            "mode_a_ptolemy73_cleared": sum(r["mode_a_ptolemy73"]["pred_cleared_total"] for r in agg_60k),
            "mode_a_ptolemy73_R1_precision": round(
                sum(r["counts"]["R_1"] for r in agg_60k)
                / max(1, sum(r["mode_a_ptolemy73"]["pred_cleared_total"] for r in agg_60k)),
                6,
            ),
            "mode_b_k1_R1_rate": round(
                sum(r["mode_b_cayley_cone"]["sector_occupancy"]["k=1"]["R_1"] for r in agg_60k)
                / max(1, sum(r["mode_b_cayley_cone"]["sector_occupancy"]["k=1"]["total"] for r in agg_60k)),
                6,
            ),
            "mode_b_k2_R1_rate": round(
                sum(r["mode_b_cayley_cone"]["sector_occupancy"]["k=2"]["R_1"] for r in agg_60k)
                / max(1, sum(r["mode_b_cayley_cone"]["sector_occupancy"]["k=2"]["total"] for r in agg_60k)),
                6,
            ),
            "mode_b_kge3_R1_rate": round(
                sum(r["mode_b_cayley_cone"]["sector_occupancy"]["k>=3"]["R_1"] for r in agg_60k)
                / max(1, sum(r["mode_b_cayley_cone"]["sector_occupancy"]["k>=3"]["total"] for r in agg_60k)),
                6,
            ),
        },
        "goldbach_518k": {
            "total_S_odd": sum(r["S_odd_card"] for r in agg_518k),
            "total_R1": sum(r["counts"]["R_1"] for r in agg_518k),
            "total_R2": sum(r["counts"]["R_2"] for r in agg_518k),
            "total_R3": sum(r["counts"]["R_3"] for r in agg_518k),
            "total_CC": sum(r["counts"]["CC"] for r in agg_518k),
            "mode_a_ptolemy73_cleared": sum(r["mode_a_ptolemy73"]["pred_cleared_total"] for r in agg_518k),
            "mode_a_ptolemy73_R1_precision": round(
                sum(r["counts"]["R_1"] for r in agg_518k)
                / max(1, sum(r["mode_a_ptolemy73"]["pred_cleared_total"] for r in agg_518k)),
                6,
            ),
            "mode_b_k1_R1_rate": round(
                sum(r["mode_b_cayley_cone"]["sector_occupancy"]["k=1"]["R_1"] for r in agg_518k)
                / max(1, sum(r["mode_b_cayley_cone"]["sector_occupancy"]["k=1"]["total"] for r in agg_518k)),
                6,
            ),
            "mode_b_k2_R1_rate": round(
                sum(r["mode_b_cayley_cone"]["sector_occupancy"]["k=2"]["R_1"] for r in agg_518k)
                / max(1, sum(r["mode_b_cayley_cone"]["sector_occupancy"]["k=2"]["total"] for r in agg_518k)),
                6,
            ),
            "mode_b_kge3_R1_rate": round(
                sum(r["mode_b_cayley_cone"]["sector_occupancy"]["k>=3"]["R_1"] for r in agg_518k)
                / max(1, sum(r["mode_b_cayley_cone"]["sector_occupancy"]["k>=3"]["total"] for r in agg_518k)),
                6,
            ),
        },
    }

    elapsed_internal = time.perf_counter() - t0
    timings = {
        "wave_raster_propagation": round(t_raster, 4),
        "goldbach_ablation": round(t_goldbach, 4),
        "legendre_ablation": round(t_legendre, 4),
    }

    receipt_path = lab_dir / "receipt_r8_2_w2.json"
    payload: Dict[str, Any] = {
        "run_id": "Run8.2-SecondWitness-SecantCayley-Mod12-Lab-R8.2-W2",
        "elapsed_seconds": round(elapsed_internal, 4),
        "timings_seconds": timings,
        "native_operator_receipts": receipts.to_dict(),
        "wave_raster_carrier": {
            "anchor_A": ANCHOR_A,
            "max_n": MAX_RASTER_N,
            "t_max": raster.t_max,
            "square_cutoff_primes_count": len(raster.cut_primes),
            "ptolemy_bank_le_73_count": len(primes_3_73),
            "wave0_odd_slots": len(raster.wave0_odd_slots),
            "wave0_coprime_slots": len(raster.wave0_coprime_slots),
            "total_composite_slots_populated": sum(len(w) for w in raster.wave_composites),
        },
        "ablation_summary": summary_ablation,
        "goldbach_targets": goldbach_rows,
        "legendre_shells": legendre_rows,
        "self_audit_nff_law_2c": {},
        "total_forbidden_hits": 0,
        "audit_passed": False,
        "all_checks_ok": False,
    }

    # Pass 1 write & audit
    receipt_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    audit1 = self_audit_owned_files(lab_dir, script_path)
    assert audit1["audit_passed"], f"Self-audit Pass 1 failed: {audit1}"

    receipts_ok = all(v > 0 for v in receipts.to_dict().values())
    payload["self_audit_nff_law_2c"] = audit1
    payload["total_forbidden_hits"] = audit1["total_forbidden_hits"]
    payload["audit_passed"] = bool(audit1["audit_passed"])
    payload["all_checks_ok"] = bool(receipts_ok and audit1["audit_passed"])

    # Pass 2 final write & audit
    receipt_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    audit2 = self_audit_owned_files(lab_dir, script_path)
    assert audit2["audit_passed"], f"Self-audit Pass 2 failed: {audit2}"

    print(
        json.dumps(
            {
                "run_id": payload["run_id"],
                "elapsed_seconds": payload["elapsed_seconds"],
                "timings_seconds": payload["timings_seconds"],
                "native_operator_receipts": payload["native_operator_receipts"],
                "ablation_summary": payload["ablation_summary"],
                "self_audit_nff_law_2c": audit2,
                "audit_passed": payload["audit_passed"],
                "total_forbidden_hits": payload["total_forbidden_hits"],
                "all_checks_ok": payload["all_checks_ok"],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
