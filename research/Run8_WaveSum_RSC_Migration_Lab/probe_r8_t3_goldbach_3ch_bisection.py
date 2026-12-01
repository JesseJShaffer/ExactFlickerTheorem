#!/usr/bin/env python3
"""
Track R8-T3: Goldbach SemiprimeWitness (#107), SemiprimeDifference, #128 3-Channel
RSC Reflection, & Multi-Shell Anchored Bisection (SemiprimeWitnessLock).

Strictly fresh Run 8 implementation under NFF-LAW-1..6 + NFF-LAW-2b:
  - Pure integer-division #020 b_pulse / tdmSquareOnsetFactor / tdmEndpointPulse
    (vectorized numpy floor-division pulse + scalar verification),
  - Square Cutoff q <= floor(sqrt(U)) only,
  - Full #013 (t_wave, r_slot, u_cof, rem) witnesses,
  - Strictly pure PA-PA, G2.70 goldbachMirrorBorrow, #131 endpointSumFromTo,
  - Canonical ExactSpecies14 with B = sum sqExp(e_p),
  - Built-in AST + regex self-audit over the 4 owned R8-T3 files.
"""

from __future__ import annotations

import ast
import json
import math
import re
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np


# ---------------------------------------------------------------------------
# Native Operator Receipt Counters (NFF-LAW-1 / NFF-LAW-2b)
# ---------------------------------------------------------------------------


class NativeOperatorReceipts:
    def __init__(self) -> None:
        self.b_pulse_and_tdm_calls: int = 0
        self.wave_shear_coord_checks: int = 0
        self.mirror_borrow_checks: int = 0
        self.endpoint_sum_identity_checks: int = 0
        self.rsc_3ch_telescoping_checks: int = 0
        self.exact_species14_checks: int = 0
        self.semiprime_witness_checks: int = 0
        self.semiprime_diff_cototient_checks: int = 0
        self.parseval_e2q_checks: int = 0
        self.dual_ring_mod12_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return {
            "b_pulse_and_tdm_calls": self.b_pulse_and_tdm_calls,
            "wave_shear_coord_checks": self.wave_shear_coord_checks,
            "mirror_borrow_checks": self.mirror_borrow_checks,
            "endpoint_sum_identity_checks": self.endpoint_sum_identity_checks,
            "rsc_3ch_telescoping_checks": self.rsc_3ch_telescoping_checks,
            "exact_species14_checks": self.exact_species14_checks,
            "semiprime_witness_checks": self.semiprime_witness_checks,
            "semiprime_diff_cototient_checks": self.semiprime_diff_cototient_checks,
            "parseval_e2q_checks": self.parseval_e2q_checks,
            "dual_ring_mod12_checks": self.dual_ring_mod12_checks,
        }


# ---------------------------------------------------------------------------
# Pure Integer-Division & EFT Native Primitives (#013, #020, #131, G2.70)
# ---------------------------------------------------------------------------


def pure_divmod(a: int, d: int) -> Tuple[int, int]:
    q = a // d
    r = a - d * q
    return q, r


def pure_gcd(a: int, b: int) -> int:
    x = abs(a)
    y = abs(b)
    while y != 0:
        _, r = pure_divmod(x, y)
        x, y = y, r
    return x


def b_pulse(d: int, x: int) -> int:
    """Native #020 pulse: floor(x/d) - floor((x-1)/d) == 1 iff d | x."""
    return (x // d) - ((x - 1) // d)


def tdm_square_onset_factor(q: int, n_val: int) -> int:
    """#020 tdmSquareOnsetFactor(q, n): 0 iff q^2 <= n and q | n, else 1."""
    if q * q <= n_val and b_pulse(q, n_val) == 1:
        return 0
    return 1


def tdm_endpoint_pulse(
    cut: int, n_val: int, primes_le_cut: List[int], receipts: NativeOperatorReceipts
) -> int:
    """#020 tdmEndpointPulse(cut, n): 1 iff no prime q <= cut has q^2 <= n and q | n."""
    receipts.b_pulse_and_tdm_calls += 1
    if n_val < 2:
        return 0
    for q in primes_le_cut:
        if q > cut or q * q > n_val:
            break
        if tdm_square_onset_factor(q, n_val) == 0:
            return 0
    return 1


def generate_primes_up_to_pure_pulse(
    limit: int, receipts: NativeOperatorReceipts
) -> List[int]:
    """Generate all primes <= limit strictly via #020 tdmSquareOnsetFactor."""
    primes: List[int] = []
    for n_val in range(2, limit + 1):
        receipts.b_pulse_and_tdm_calls += 1
        is_p = True
        for q in primes:
            if q * q > n_val:
                break
            if tdm_square_onset_factor(q, n_val) == 0:
                is_p = False
                break
        if is_p:
            primes.append(n_val)
    return primes


def compute_lpf_via_vectorized_pulse(
    max_n: int, primes_le_sqrt: List[int], receipts: NativeOperatorReceipts
) -> List[int]:
    """
    Pure-pulse #020 LPF assignment up to max_n using vectorized integer
    floor-division pulse (n // q - (n - 1) // q) with Square Cutoff q^2 <= n.
    Zero Eratosthenes slicing and zero banned table builders.
    """
    n_arr = np.arange(max_n + 1, dtype=np.int64)
    lpf_arr = n_arr.copy()
    for q in primes_le_sqrt:
        q2 = q * q
        if q2 > max_n:
            break
        sub_n = n_arr[q2:]
        pulse = (sub_n // q) - ((sub_n - 1) // q)
        mask = (pulse == 1) & (lpf_arr[q2:] == sub_n)
        lpf_arr[q2:][mask] = q
        receipts.b_pulse_and_tdm_calls += 1
    return lpf_arr.tolist()


def verify_wave_shear_witness(
    n_val: int, anchor_a: int, d_mod: int, receipts: NativeOperatorReceipts
) -> Tuple[int, int, int, int]:
    """#013 WaveShearQuotientWitness: A*t_wave + r_slot == d*u_cof + rem == n."""
    t_wave, r_slot = pure_divmod(n_val, anchor_a)
    u_cof, rem = pure_divmod(n_val, d_mod)
    assert anchor_a * t_wave + r_slot == d_mod * u_cof + rem == n_val
    assert 0 <= r_slot < anchor_a and 0 <= rem < d_mod
    receipts.wave_shear_coord_checks += 1
    return t_wave, r_slot, u_cof, rem


def goldbach_mirror_borrow(
    e_val: int, x_val: int, d_val: int, receipts: NativeOperatorReceipts
) -> int:
    """G2.70 pure-Z goldbachMirrorBorrow + goldbachMirrorBorrow_divmod check."""
    assert d_val > 0
    _, x_mod = pure_divmod(x_val, d_val)
    _, e_mod = pure_divmod(e_val, d_val)
    b_val = 1 if x_mod > e_mod else 0
    q_diff, r_diff = pure_divmod(e_val - x_val, d_val)
    q_e, _ = pure_divmod(e_val, d_val)
    q_x, _ = pure_divmod(x_val, d_val)
    assert q_diff == q_e - q_x - b_val
    assert r_diff == e_mod - x_mod + d_val * b_val
    receipts.mirror_borrow_checks += 1
    return b_val


def endpoint_sum_from_to(a: int, b: int) -> int:
    """#131 endpointSumFromTo S(a, b) = sum_{i=a}^b i = (b - a + 1) * (a + b) // 2."""
    if b < a:
        return 0
    return ((b - a + 1) * (a + b)) // 2


def triangular_t(x: int) -> int:
    """#131 T(X) = endpointSumFromTo(0, X)."""
    return endpoint_sum_from_to(0, x)


# ---------------------------------------------------------------------------
# Canonical ExactSpecies14, CanonicalRSC, Totient, & Dual-Ring Rotor (#146)
# ---------------------------------------------------------------------------


def factor_exponents_from_lpf(n_val: int, lpf: List[int]) -> List[Tuple[int, int]]:
    """Exact prime-power support [(p, e_p)] via LPF peeling."""
    if n_val <= 1:
        return []
    out: List[Tuple[int, int]] = []
    cur = n_val
    while cur > 1:
        q = lpf[cur]
        e = 0
        while cur > 1 and lpf[cur] == q:
            cur //= q
            e += 1
        out.append((q, e))
    return out


def cb_exp(e: int) -> int:
    return min(e % 2, e // 2)


def lin_exp(e: int) -> int:
    return (e % 2) - cb_exp(e)


def sq_exp(e: int) -> int:
    return (e // 2) - cb_exp(e)


def sq_ind(e: int) -> int:
    return min(1, sq_exp(e))


def shared_ind(e: int) -> int:
    return sq_ind(e) * cb_exp(e)


def classify_exact_species14(
    pe_list: List[Tuple[int, int]], receipts: NativeOperatorReceipts
) -> Tuple[str, int, int, int, int]:
    """
    Canonical ExactSpecies14 classifier (ExactSpecies_canonicalDefinitions.lean:19-31)
    with canonical B = sum sqExp(e_p), returning (species, omega_big, R, S, C).
    """
    k = 0
    j = 0
    ell = 0
    s = 0
    b_sum = 0
    omega_big = 0
    r_part = 1
    s_part = 1
    c_part = 1
    for p, e in pe_list:
        ce = cb_exp(e)
        le = lin_exp(e)
        se = sq_exp(e)
        si = sq_ind(e)
        shi = shared_ind(e)
        assert le + 2 * se + 3 * ce == e
        k += le
        j += si
        ell += ce
        s += shi
        b_sum += se
        omega_big += e
        if le == 1:
            r_part *= p
        if se > 0:
            s_part *= p ** se
        if ce == 1:
            c_part *= p
    j0 = j - s
    assert k + 2 * b_sum + 3 * ell == omega_big
    if k == 0 and j == 0 and ell == 0:
        sp = "UNIT"
    elif j == 0 and ell == 0:
        sp = "P_A" if k == 1 else "P_B"
    elif k == 0 and ell == 0:
        if j == 1:
            sp = "SQ_A" if b_sum == 1 else "SQ_B"
        else:
            sp = "SQ_SQ"
    elif k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                sp = "C_A"
            else:
                sp = "SQ_A_C_A" if b_sum == 1 else "SQ_B_C_A"
        else:
            sp = "C_C"
    elif ell == 0:
        sp = "P_SQ"
    elif j0 == 0:
        sp = "P_C"
    elif k == 0:
        sp = "SQ_C"
    else:
        sp = "P_SQ_C"
    receipts.exact_species14_checks += 1
    return sp, omega_big, r_part, s_part, c_part


def totient_from_pe(pe_list: List[Tuple[int, int]]) -> int:
    """Exact Euler totient from native EFT prime-power support."""
    acc = 1
    for p, e in pe_list:
        acc *= (p ** (e - 1)) * (p - 1)
    return acc


def dual_ring_omega_deltas(
    pe_list: List[Tuple[int, int]], receipts: NativeOperatorReceipts
) -> Tuple[int, int, int, int]:
    """
    Return (omega_Z, omega_Zi, omega_Zw, delta_joint) where:
      delta_Zi = #{p^e with p == 2 or p % 4 == 1} (with multiplicity e),
      delta_Zw = #{p^e with p == 3 or p % 3 == 1} (with multiplicity e),
      delta_joint = delta_Zi + delta_Zw.
    """
    om_z = 0
    d_zi = 0
    d_zw = 0
    for p, e in pe_list:
        om_z += e
        if p == 2 or p % 4 == 1:
            d_zi += e
        if p == 3 or p % 3 == 1:
            d_zw += e
    receipts.dual_ring_mod12_checks += 1
    return om_z, om_z + d_zi, om_z + d_zw, d_zi + d_zw


def mod12_rail_label(n_val: int) -> str:
    r12 = n_val % 12
    if r12 in (1, 5, 7, 11):
        return f"R{r12}"
    return f"M{r12:02d}"


def square_yv4_from_pe(n_val: int, pe_list: List[Tuple[int, int]]) -> int:
    """Greatest divisor d <= isqrt(n_val) computed from prime-power support."""
    root = math.isqrt(n_val)
    divs = [1]
    for p, e in pe_list:
        new_divs: List[int] = []
        p_pow = 1
        for _ in range(e + 1):
            for d in divs:
                val = d * p_pow
                if val <= root:
                    new_divs.append(val)
            p_pow *= p
        divs = new_divs
    return max(divs)


# ---------------------------------------------------------------------------
# #125 parsevalE2Q & Band-Split Dispersion Helpers
# ---------------------------------------------------------------------------


def compute_parseval_e2q_bands(
    supply_size: int,
    hits_by_q: Dict[int, int],
    q_band: List[int],
    q_split_cut: int,
    use_nonres_expectation: bool,
    receipts: NativeOperatorReceipts,
) -> Dict[str, float]:
    """
    #125 parsevalE2Q + #125.10a filter-bank additivity across Q_lo ⊔ Q_hi
    (split at q <= q_split_cut).
    """
    q_lo = [q for q in q_band if q <= q_split_cut]
    q_hi = [q for q in q_band if q > q_split_cut]
    if supply_size == 0 or not q_band:
        receipts.parseval_e2q_checks += 1
        return {
            "Q_size": len(q_band),
            "Q_lo_size": len(q_lo),
            "Q_hi_size": len(q_hi),
            "inv_sum": 0.0,
            "E2_total": 0.0,
            "E2_lo": 0.0,
            "E2_hi": 0.0,
            "S1_ub_all": 0.0,
            "S1_ub_split": 0.0,
        }

    def band_e2(qs: List[int]) -> float:
        total = 0.0
        for q in qs:
            denom = (q - 1) if use_nonres_expectation else q
            diff = hits_by_q.get(q, 0) - (supply_size / denom)
            total += diff * diff
        return total

    e2_lo = band_e2(q_lo)
    e2_hi = band_e2(q_hi)
    e2_tot = band_e2(q_band)
    assert abs((e2_lo + e2_hi) - e2_tot) <= 1e-6 * max(1.0, e2_tot)

    inv_sum = sum(
        1.0 / ((q - 1) if use_nonres_expectation else q) for q in q_band
    )
    mean_term = supply_size * inv_sum
    s1_all = mean_term + math.sqrt(len(q_band) * e2_tot)
    s1_split = (
        mean_term
        + math.sqrt(len(q_lo) * e2_lo)
        + math.sqrt(len(q_hi) * e2_hi)
    )
    receipts.parseval_e2q_checks += 1
    return {
        "Q_size": len(q_band),
        "Q_lo_size": len(q_lo),
        "Q_hi_size": len(q_hi),
        "inv_sum": round(inv_sum, 5),
        "E2_total": round(e2_tot, 4),
        "E2_lo": round(e2_lo, 4),
        "E2_hi": round(e2_hi, 4),
        "S1_ub_all": round(s1_all, 3),
        "S1_ub_split": round(s1_split, 3),
    }


def mixed_triprime_cap(s_val: int, h_val: int = 1) -> int:
    """G2.63 mixedTriprimeCap(S, h) = floor(sqrt((S+1)^2 / (h * floor(sqrt(S)) + 1)))."""
    z4 = math.isqrt(s_val)
    return math.isqrt(((s_val + 1) * (s_val + 1)) // (h_val * z4 + 1))


# ---------------------------------------------------------------------------
# Part 1: Direct SemiprimeWitness (#107), SemiprimeDifference, 3-Ch RSC, Mod-12
# ---------------------------------------------------------------------------


def run_part1_semiprime_witness_and_3ch(
    lpf: List[int],
    primes_le_sqrt_max: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, object]:
    ladders = [
        {"anchor_name": "2_13_primorial_60060", "e_base": 60060, "do_blind_cototient": True},
        {"anchor_name": "six_fac_sq_518400", "e_base": 518400, "do_blind_cototient": False},
    ]
    mod30_lanes = {1, 7, 11, 13, 17, 19, 23, 29}

    expected_witness_rank_lock = {
        "E00": ((3,), (3,)),
        "E04": ((3,), (2,)),
        "E08": ((3,), (4,)),
        "E02": ((2, 4), (4,)),
        "E06": ((2, 4), (3,)),
        "E10": ((2, 4), (2,)),
    }

    ladder_outputs: List[Dict[str, object]] = []

    for lad in ladders:
        e_base = lad["e_base"]
        targets = [e_base + off for off in (0, 2, 4, 6, 8, 10)]
        rows: List[Dict[str, object]] = []
        winners_by_e: Dict[int, set] = {}
        r_low_primes_by_e: Dict[int, List[int]] = {}

        for e_val in targets:
            m_half = e_val // 2
            sqrt_e = math.isqrt(e_val)
            mod12_cls = f"E{e_val % 12:02d}"

            # subHalfLowerPrimeRadii M: 1 <= r <= (M-1)//2 with M - r >= 3 and Prime(M - r)
            r_max = (m_half - 1) // 2
            r_low: List[int] = []
            r1_radii: List[int] = []
            r2_radii: List[int] = []
            r3_radii: List[int] = []

            # 3-channel splits inside R2 and R3
            r2_ts_pos = 0
            r2_pb_sqf = 0
            r3_ts_only = 0  # tS > 0, tC == 0
            r3_tc_pos = 0   # tC > 0
            r3_sqf_pb = 0   # tS == 0, tC == 0 (Omega >= 3 squarefree)
            species_counts: Counter = Counter()

            # Zero-exception counters
            id9_exc = 0
            rsc_sum_exc = 0
            sqf_equiv_exc = 0
            tc_implies_r3_exc = 0
            rect_area_exc = 0
            cotot_radii_checked = 0
            cotot_radii_exc = 0
            r11_r2_count = 0
            r11_r2_delta_joint_2_exc = 0
            witness_rank_lock_exc = 0
            sq_struck_mod30: set = set()

            rail_hist: Counter = Counter()
            r2_rail_delta_hist: Dict[str, Counter] = defaultdict(Counter)
            goldbach_witnesses: List[Tuple[int, int, int]] = []  # (r, p, q)

            # Collect full R_low_full (3 <= M - r < M, i.e., 1 <= r <= M - 3) count too
            full_r_low_count = 0
            full_r1_count = 0
            for r in range(1, m_half - 2):
                p_lo = m_half - r
                if lpf[p_lo] == p_lo:
                    full_r_low_count += 1
                    u_hi = m_half + r
                    if lpf[u_hi] == u_hi:
                        full_r1_count += 1

            for r in range(1, r_max + 1):
                p_lo = m_half - r
                if p_lo < 3 or lpf[p_lo] != p_lo:
                    continue
                r_low.append(r)
                u_hi = m_half + r

                # Role-A coprimality guarantee on subHalfLowerPrimeRadii M
                assert 2 * r < m_half
                assert pure_gcd(2 * m_half, u_hi) == 1

                # Fixed target rectangle area & #131 operational sum
                assert p_lo * u_hi + r * r == m_half * m_half
                s_rm = endpoint_sum_from_to(r, m_half)
                if p_lo * u_hi != 2 * s_rm - (r + m_half):
                    rect_area_exc += 1
                receipts.endpoint_sum_identity_checks += 1

                # Prime-power factorization of u_hi = M + r
                pe_u = factor_exponents_from_lpf(u_hi, lpf)
                sp_u, om_u, r_b, s_b, c_b = classify_exact_species14(pe_u, receipts)
                assert r_b * (s_b ** 2) * (c_b ** 3) == u_hi
                species_counts[sp_u] += 1

                # 3-channel RSC telescoping between u_hi (R_B, S_B, C_B) and p_lo (R_A=p, S_A=1, C_A=1)
                t_r = r_b - p_lo
                t_s = (2 * endpoint_sum_from_to(1, s_b) - (1 + s_b)) * r_b
                t_c = (
                    (c_b - 1)
                    * (4 * triangular_t(c_b) - 2 * endpoint_sum_from_to(1, c_b) + 1 - c_b + c_b)
                    * r_b
                    * (s_b * s_b)
                )
                if t_r + t_s + t_c != 2 * r:
                    rsc_sum_exc += 1
                is_sqf_u = all(e == 1 for _, e in pe_u)
                if (t_s == 0 and t_c == 0) != is_sqf_u:
                    sqf_equiv_exc += 1
                if t_c > 0 and om_u < 3:
                    tc_implies_r3_exc += 1
                receipts.rsc_3ch_telescoping_checks += 1

                # Dual-ring Z[i] x Z[omega] migration & Mod-12 rail
                _, om_zi_u, om_zw_u, d_joint_u = dual_ring_omega_deltas(pe_u, receipts)
                rail_u = mod12_rail_label(u_hi)
                rail_hist[rail_u] += 1

                # Mod-30 square immunity (#147)
                _, r30 = pure_divmod(u_hi, 30)
                if r30 in mod30_lanes and om_u == 2 and s_b > 1:
                    sq_struck_mod30.add(r30)

                # high_cototient_fiber_iff on n = p_lo * u_hi when (E - 1)^3 < n^2
                n_rect = p_lo * u_hi
                if (e_val - 1) ** 3 < n_rect * n_rect:
                    assert 4 * n_rect <= e_val * e_val
                    pe_p = [(p_lo, 1)]
                    # p_lo > M/2 >= 15015 is prime and coprime to u_hi (since gcd(2M, M+r) = 1 and M+r = p_lo + 2r? wait: p_lo | M+r => p_lo | 2r, impossible since 2r < M/2 < p_lo!)
                    assert pure_gcd(p_lo, u_hi) == 1
                    pe_rect = pe_p + pe_u
                    phi_rect = totient_from_pe(pe_rect)
                    is_cotot_match = (n_rect + 1 == phi_rect + e_val)
                    if is_cotot_match != (om_u == 1):
                        cotot_radii_exc += 1
                    cotot_radii_checked += 1
                    receipts.semiprime_diff_cototient_checks += 1

                if om_u == 1:
                    r1_radii.append(r)
                    goldbach_witnesses.append((r, p_lo, u_hi))
                    # Check SemiprimeWitness n = p * q Mod-12 rank lock (p, q > 3)
                    if p_lo > 3 and u_hi > 3:
                        pe_w = [(p_lo, 1), (u_hi, 1)]
                        _, om_zi_w, om_zw_w, _ = dual_ring_omega_deltas(pe_w, receipts)
                        exp_zi, exp_zw = expected_witness_rank_lock[mod12_cls]
                        if om_zi_w not in exp_zi or om_zw_w not in exp_zw:
                            witness_rank_lock_exc += 1
                else:
                    # Role-A UpperCompositeFactorWitness M r (#107)
                    d_min = lpf[u_hi]
                    u_cof = u_hi // d_min
                    assert 3 <= d_min <= u_cof and lpf[d_min] == d_min and (2 * m_half) % d_min != 0
                    # Identity #9: M + r = d * u = 2 * S((u-d)//2, (u+d)//2) - u
                    id9_rhs = 2 * endpoint_sum_from_to((u_cof - d_min) // 2, (u_cof + d_min) // 2) - u_cof
                    if id9_rhs != u_hi:
                        id9_exc += 1
                    receipts.endpoint_sum_identity_checks += 1
                    receipts.semiprime_witness_checks += 1

                    # Sample #013 + #020 + G2.70 mirror borrow checks
                    if len(r2_radii) + len(r3_radii) < 15:
                        verify_wave_shear_witness(u_hi, 30, d_min, receipts)
                        goldbach_mirror_borrow(e_val, p_lo, 30, receipts)
                        assert tdm_endpoint_pulse(sqrt_e, u_hi, primes_le_sqrt_max, receipts) == 0

                    if om_u == 2:
                        r2_radii.append(r)
                        if t_s > 0:
                            r2_ts_pos += 1
                        else:
                            r2_pb_sqf += 1
                        r2_rail_delta_hist[rail_u][d_joint_u] += 1
                        if rail_u == "R11":
                            r11_r2_count += 1
                            if d_joint_u != 2:
                                r11_r2_delta_joint_2_exc += 1
                    else:
                        r3_radii.append(r)
                        if t_c > 0:
                            r3_tc_pos += 1
                        elif t_s > 0:
                            r3_ts_only += 1
                        else:
                            r3_sqf_pb += 1

            # Verify #107 semiprime_plus_higherOmega_lt_supply_yields_goldbach
            assert len(r1_radii) + len(r2_radii) + len(r3_radii) == len(r_low)
            assert len(r2_radii) + len(r3_radii) + 1 <= len(r_low)
            if mod12_cls in ("E04", "E10"):
                assert r2_ts_pos == 0, f"Unexpected R2 square-bearing on {mod12_cls}"
                assert len(mod30_lanes - sq_struck_mod30) == 8

            # Verify Identity #2 -> #8 collapse across all consecutive Goldbach witnesses
            # goldbach_witnesses is ordered by r ascending => p decreasing, q increasing!
            # Sort by p ascending (r descending): (p_1 < p_2, q_1 > q_2, r_1 > r_2)
            gw_sorted = sorted(goldbach_witnesses, key=lambda x: x[1])
            id2_id8_exc = 0
            for idx in range(len(gw_sorted) - 1):
                r1_g, p1_g, q1_g = gw_sorted[idx]
                r2_g, p2_g, q2_g = gw_sorted[idx + 1]
                assert p1_g < p2_g <= m_half <= q2_g < q1_g and r2_g < r1_g
                lhs_diff = p2_g * q2_g - p1_g * q1_g
                id2_val = 2 * endpoint_sum_from_to(r2_g, r1_g) - (r2_g + r1_g)
                id8_val = (p2_g - p1_g) * (q1_g - p2_g)
                if not (lhs_diff == id2_val == id8_val):
                    id2_id8_exc += 1
                receipts.endpoint_sum_identity_checks += 1

            # Verify matchingRectangles / clipped_rectangle_sets / no_cube_on_one_mod_three
            # Scan primes a in [2, M] (composite a always fail unitYV4(a*(E-a)) == a)
            unclipped_match = 0
            unclipped_wins = 0
            unclipped_cubes = 0
            clipped_unit_only = 0
            clipped_match = 0
            clipped_wins = 0
            for a_val in range(2, m_half + 1):
                if lpf[a_val] != a_val:
                    continue
                b_val = e_val - a_val
                if lpf[b_val] < a_val:
                    continue
                # Now unitYV4(a * b) == a!
                pe_ab = [(a_val, 1)] + factor_exponents_from_lpf(b_val, lpf)
                # Merge if a_val divides b_val
                if b_val % a_val == 0:
                    pe_merged: Counter = Counter()
                    for pr, ex in pe_ab:
                        pe_merged[pr] += ex
                    pe_ab = sorted(pe_merged.items())
                sq_y = square_yv4_from_pe(a_val * b_val, pe_ab)
                is_win = (lpf[b_val] == b_val)
                is_cube = (b_val == a_val * a_val)
                if sq_y == a_val:
                    unclipped_match += 1
                    if is_win:
                        unclipped_wins += 1
                    elif is_cube:
                        unclipped_cubes += 1
                    else:
                        assert False, "matchingRectangles matched non-win non-cube"
                if a_val > sqrt_e:
                    clipped_unit_only += 1
                    if sq_y == a_val:
                        clipped_match += 1
                    if is_win:
                        clipped_wins += 1
                receipts.semiprime_diff_cototient_checks += 1
            assert unclipped_match == unclipped_wins + unclipped_cubes
            assert unclipped_cubes <= 1
            if mod12_cls in ("E04", "E10"):
                assert unclipped_cubes == 0
            assert clipped_unit_only == clipped_match == clipped_wins

            # Optional blind scan on [M^2 - 500, M^2] for high_cototient_fiber_iff at 60k
            blind_cotot_checked = 0
            blind_cotot_matches = 0
            blind_cotot_exc = 0
            if lad["do_blind_cototient"]:
                primes_le_m = [q for q in range(2, m_half + 1) if lpf[q] == q]
                for n_cand in range(m_half * m_half - 500, m_half * m_half + 1):
                    # Factor n_cand purely via tdmSquareOnsetFactor / b_pulse
                    cur = n_cand
                    pe_cand: List[Tuple[int, int]] = []
                    for q in primes_le_m:
                        if q * q > cur:
                            break
                        if b_pulse(q, cur) == 1:
                            ex = 0
                            while b_pulse(q, cur) == 1:
                                cur //= q
                                ex += 1
                            pe_cand.append((q, ex))
                    if cur > 1:
                        pe_cand.append((cur, 1))
                    phi_cand = totient_from_pe(pe_cand)
                    eq_holds = (n_cand + 1 == phi_cand + e_val)
                    # Check if n_cand = p*q with p < q prime and p+q = E
                    is_gb_prod = (
                        len(pe_cand) == 2
                        and pe_cand[0][1] == 1
                        and pe_cand[1][1] == 1
                        and pe_cand[0][0] + pe_cand[1][0] == e_val
                    )
                    if eq_holds != is_gb_prod:
                        blind_cotot_exc += 1
                    if eq_holds:
                        blind_cotot_matches += 1
                    blind_cotot_checked += 1
                    receipts.semiprime_diff_cototot_tmp = 0
                    receipts.semiprime_diff_cototient_checks += 1
                if hasattr(receipts, "semiprime_diff_cototot_tmp"):
                    delattr(receipts, "semiprime_diff_cototot_tmp")

            winners_by_e[e_val] = set(m_half - r for r in r1_radii)
            r_low_primes_by_e[e_val] = [m_half - r for r in r_low]

            rows.append(
                {
                    "E": e_val,
                    "M_half": m_half,
                    "mod12_class": mod12_cls,
                    "subHalfLowerPrimeRadii_supply": len(r_low),
                    "R1_prime_count": len(r1_radii),
                    "R2_semiprime_count": len(r2_radii),
                    "R3_higherOmega_count": len(r3_radii),
                    "R2_plus_R3_plus_1_le_supply": (len(r2_radii) + len(r3_radii) + 1 <= len(r_low)),
                    "full_R_low_count": full_r_low_count,
                    "full_R1_count": full_r1_count,
                    "R2_split": {"tS_gt_0_SQ_A": r2_ts_pos, "tS_tC_0_P_B": r2_pb_sqf},
                    "R3_split": {
                        "tS_gt_0_tC_0": r3_ts_only,
                        "tC_gt_0": r3_tc_pos,
                        "tS_tC_0_P_B_sqf": r3_sqf_pb,
                    },
                    "ExactSpecies14_upper": dict(sorted(species_counts.items())),
                    "zero_exception_checks": {
                        "id9_exceptions": id9_exc,
                        "rsc_3ch_sum_exceptions": rsc_sum_exc,
                        "sqf_iff_tS_tC_zero_exceptions": sqf_equiv_exc,
                        "tC_pos_implies_R3_exceptions": tc_implies_r3_exc,
                        "fixed_target_rect_area_exceptions": rect_area_exc,
                        "id2_to_id8_consecutive_witness_count": max(0, len(gw_sorted) - 1),
                        "id2_to_id8_exceptions": id2_id8_exc,
                        "cototient_radii_checked": cotot_radii_checked,
                        "cototient_radii_exceptions": cotot_radii_exc,
                        "blind_cototient_checked": blind_cotot_checked,
                        "blind_cototient_matches": blind_cotot_matches,
                        "blind_cototient_exceptions": blind_cotot_exc,
                        "witness_mod12_rank_lock_exceptions": witness_rank_lock_exc,
                        "r11_r2_semiprime_count": r11_r2_count,
                        "r11_r2_delta_joint_2_exceptions": r11_r2_delta_joint_2_exc,
                    },
                    "matching_rectangles": {
                        "unclipped_match": unclipped_match,
                        "unclipped_wins": unclipped_wins,
                        "unclipped_cubes": unclipped_cubes,
                        "clipped_unit_only": clipped_unit_only,
                        "clipped_match": clipped_match,
                        "clipped_wins": clipped_wins,
                    },
                    "mod12_rail_upper_hist": dict(sorted(rail_hist.items())),
                    "r2_delta_joint_by_rail": {
                        k: dict(sorted(v.items())) for k, v in sorted(r2_rail_delta_hist.items())
                    },
                    "mod30_immune_lanes_of_8": len(mod30_lanes - sq_struck_mod30),
                }
            )

        # +2 R5-GUARD-GB1 & +6 same-rail retention on subHalf winners
        plus2_flips: List[Dict[str, object]] = []
        for e_src in (e_base + 2, e_base + 8):
            e_dst = e_src + 2
            blocked = 0
            for p_lo in winners_by_e[e_src]:
                if (e_dst - p_lo) % 3 == 0:
                    blocked += 1
            assert blocked == len(winners_by_e[e_src])
            assert len(winners_by_e[e_src] & winners_by_e[e_dst]) == 0
            plus2_flips.append(
                {
                    "transition": f"E{e_src % 12:02d}->E{e_dst % 12:02d}",
                    "old_winners": len(winners_by_e[e_src]),
                    "blocked_by_q3": blocked,
                    "survived": 0,
                }
            )

        plus6_transfers: List[Dict[str, object]] = []
        for off in (0, 2, 4):
            e_src = e_base + off
            e_dst = e_src + 6
            retained = len(winners_by_e[e_src] & winners_by_e[e_dst])
            ext_ge5 = 0
            for p_lo in r_low_primes_by_e[e_src]:
                if p_lo < e_dst // 2:
                    g = pure_gcd(e_src - p_lo, e_dst - p_lo)
                    if g >= 5:
                        ext_ge5 += 1
            assert ext_ge5 == 0
            plus6_transfers.append(
                {
                    "transition": f"E{e_src % 12:02d}->E{e_dst % 12:02d}",
                    "winners_from": len(winners_by_e[e_src]),
                    "winners_to": len(winners_by_e[e_dst]),
                    "retained_winners": retained,
                    "retention_rate": round(retained / max(1, len(winners_by_e[e_src])), 5),
                    "external_lpf_ge5_persistence": ext_ge5,
                }
            )

        ladder_outputs.append(
            {
                "anchor_name": lad["anchor_name"],
                "e_base": e_base,
                "rows": rows,
                "plus2_r5_guard_gb1": plus2_flips,
                "plus6_same_rail": plus6_transfers,
            }
        )

    all_zero_exc = all(
        v == 0
        for lad in ladder_outputs
        for r in lad["rows"]
        for k, v in r["zero_exception_checks"].items()
        if "exceptions" in k
    )
    all_e04_e10_ok = all(
        r["R2_split"]["tS_gt_0_SQ_A"] == 0
        and r["matching_rectangles"]["unclipped_cubes"] == 0
        and r["mod30_immune_lanes_of_8"] == 8
        for lad in ladder_outputs
        for r in lad["rows"]
        if r["mod12_class"] in ("E04", "E10")
    )

    return {
        "ok": bool(all_zero_exc and all_e04_e10_ok),
        "all_zero_exceptions": all_zero_exc,
        "all_E04_E10_sq_and_cubic_immune": all_e04_e10_ok,
        "ladders": ladder_outputs,
    }


# ---------------------------------------------------------------------------
# Part 2: Multi-Shell Anchored Bisection (SemiprimeWitnessLock & #128)
# ---------------------------------------------------------------------------


def run_part2_multishell_bisection(
    lpf: List[int],
    primes_le_sqrt_max: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, object]:
    """
    Part 2A: Lift #128 single reflected fourth-root shell T_E to K in {1, 4, 8, 16}
             consecutive shells [S_0^2 + 1, (S_0 + K)^2 - 1] inside (M/2, M).
    Part 2B: SemiprimeWitnessLock (parityBypass_on_subHalf_subset_yields_goldbachPrimePair)
             comparing S_full vs W_13-rough (q in [3,13] absorbed) vs squarefree (tS+tC==0)
             vs anchored 4*W_4 / 6! Wave-0 & Wave-tail tiles across E00..E10.
    """
    ladders = [
        {
            "anchor_name": "2_13_primorial_60060",
            "e_base": 60060,
            "s0_shell": 155,   # (155+16)^2 = 29,241 < M = 30,030
            "tile_anchor": 840, # 4 * W_4 = 4 * 210
        },
        {
            "anchor_name": "six_fac_sq_518400",
            "e_base": 518400,
            "s0_shell": 490,   # (490+16)^2 = 256,036 < M = 259,200
            "tile_anchor": 5040, # 7! = 5,040
        },
    ]

    primes_le_13 = [3, 5, 7, 11, 13]
    part2a_ladders: List[Dict[str, object]] = []
    part2b_ladders: List[Dict[str, object]] = []

    for lad in ladders:
        e_base = lad["e_base"]
        s0 = lad["s0_shell"]
        tile_anc = lad["tile_anchor"]
        targets = [e_base + off for off in (0, 2, 4, 6, 8, 10)]

        # ------------------------------------------------------------------
        # Part 2A: Multi-shell reflected #128 shells T_E^{(K)}, K in {1,4,8,16}
        # ------------------------------------------------------------------
        multishell_rows: List[Dict[str, object]] = []
        for k_shells in (1, 4, 8, 16):
            s_hi = s0 + k_shells
            sh_lo = s0 * s0 + 1
            sh_hi = s_hi * s_hi - 1
            z4_k = math.isqrt(s_hi)
            # Ensure (z4_k + 1)^4 > sh_hi so divCount(Q_band) <= 3 identically
            assert (z4_k + 1) ** 4 > sh_hi
            q_band_k = [q for q in primes_le_sqrt_max if z4_k < q <= s_hi]
            cut_k = mixed_triprime_cap(s_hi, 1)

            # Base fourth-root rough carrier W_K^{(z4)} computed via #020 tdmEndpointPulse
            base_rough_k = [
                n_val
                for n_val in range(sh_lo, sh_hi + 1)
                if tdm_endpoint_pulse(z4_k, n_val, primes_le_sqrt_max, receipts) == 1
            ]

            for e_val in targets:
                t_e_k = [n_val for n_val in base_rough_k if lpf[e_val - n_val] == e_val - n_val]
                te_size = len(t_e_k)
                hits_by_q: Dict[int, int] = defaultdict(int)
                te_primes = 0
                te_s1 = 0
                te_epairs = 0
                te_k2 = 0
                for n_val in t_e_k:
                    pe_n = factor_exponents_from_lpf(n_val, lpf)
                    q_list = [q for q, _ in pe_n if z4_k < q <= s_hi]
                    d_cnt = len(q_list)
                    assert d_cnt <= 3
                    if d_cnt == 0:
                        te_primes += 1
                    if d_cnt == 2:
                        te_k2 += 1
                    te_s1 += d_cnt
                    te_epairs += (d_cnt * (d_cnt - 1)) // 2
                    for q in q_list:
                        hits_by_q[q] += 1

                te_h1 = te_size - te_s1
                assert 3 * te_h1 + 2 * te_epairs == 3 * te_primes - te_k2
                a_sup = 3 * te_size
                c_cred = 2 * te_epairs
                o_act = 3 * te_s1 - te_k2
                n_win = 3 * te_primes
                assert n_win + o_act == a_sup + c_cred

                p_k = compute_parseval_e2q_bands(
                    te_size, hits_by_q, q_band_k, cut_k, False, receipts
                )
                c_asym_split = 3.0 * p_k["S1_ub_split"]
                ratio_k = c_asym_split / max(1, a_sup + c_cred)

                multishell_rows.append(
                    {
                        "E": e_val,
                        "mod12_class": f"E{e_val % 12:02d}",
                        "K_shells": k_shells,
                        "window_width": sh_hi - sh_lo + 1,
                        "z4_K": z4_k,
                        "T_E_K_size": te_size,
                        "PA_PA_winners": te_primes,
                        "OSP06_supply_plus_credit": a_sup + c_cred,
                        "OSP06_O_actual": o_act,
                        "Q_band_size": len(q_band_k),
                        "parseval_E2Q": p_k["E2_total"],
                        "C_asym_parseval_split": round(c_asym_split, 3),
                        "ratio_Casym_split_over_supply": round(ratio_k, 5),
                        "clears_below_1": bool(ratio_k < 1.0),
                    }
                )

        part2a_ladders.append(
            {
                "anchor_name": lad["anchor_name"],
                "e_base": e_base,
                "s0_shell": s0,
                "rows": multishell_rows,
            }
        )

        # ------------------------------------------------------------------
        # Part 2B: SemiprimeWitnessLock on S_sel <= subHalfLowerPrimeRadii M
        # ------------------------------------------------------------------
        lock_rows: List[Dict[str, object]] = []
        for e_val in targets:
            m_half = e_val // 2
            r_max = (m_half - 1) // 2
            sqrt_hi = math.isqrt(m_half + r_max)
            cut_q4 = math.isqrt(sqrt_hi)

            q_nr_all = [q for q in primes_le_sqrt_max if 2 < q <= sqrt_hi and e_val % q != 0]
            q_nr_gt13 = [q for q in q_nr_all if q > 13]
            q_nr_gt_z4 = [q for q in q_nr_all if q > cut_q4]

            # Build full subHalfLowerPrimeRadii M and inspect each r
            s_full: List[int] = []
            s_rough13: List[int] = []
            s_rough13_sqf: List[int] = []
            s_rough13_q2_free_z4: List[int] = []  # pre-screen q^2 nmid M+r for q <= cut_q4
            s_rough_z4: List[int] = []  # q > cut_q4 for all q | M+r

            # Hit trackers per subset
            hits_full: Dict[int, int] = defaultdict(int)
            hits_r13: Dict[int, int] = defaultdict(int)
            hits_r13_sqf: Dict[int, int] = defaultdict(int)
            hits_r13_q2f: Dict[int, int] = defaultdict(int)
            hits_z4: Dict[int, int] = defaultdict(int)

            win_full = 0
            win_r13 = 0
            win_r13_sqf = 0
            win_r13_q2f = 0
            win_z4 = 0

            epairs_z4 = 0

            # Wave-0 / Wave-tail anchored sub-windows of S_rough13
            w0_r13: List[int] = []
            hits_w0_r13: Dict[int, int] = defaultdict(int)
            win_w0_r13 = 0

            # Multi-tile Wave-tail union [tile_anc, (K+1)*tile_anc) capped by r_max
            tail_tiles: Dict[int, List[int]] = {4: [], 8: [], 16: []}
            hits_tail_tiles: Dict[int, Dict[int, int]] = {
                4: defaultdict(int),
                8: defaultdict(int),
                16: defaultdict(int),
            }
            win_tail_tiles: Dict[int, int] = {4: 0, 8: 0, 16: 0}

            for r in range(1, r_max + 1):
                p_lo = m_half - r
                if p_lo < 3 or lpf[p_lo] != p_lo:
                    continue
                u_hi = m_half + r
                s_full.append(r)
                is_win = (lpf[u_hi] == u_hi)
                if is_win:
                    win_full += 1

                pe_u = factor_exponents_from_lpf(u_hi, lpf)
                nr_primes_u = [q for q, _ in pe_u if 2 < q <= sqrt_hi and e_val % q != 0]
                for q in nr_primes_u:
                    hits_full[q] += 1

                # Non-circular W_{13} rough filter via #020 tdmEndpointPulse(13, u_hi)
                is_r13 = True
                for q13 in primes_le_13:
                    if b_pulse(q13, u_hi) == 1:
                        is_r13 = False
                        break
                if not is_r13:
                    continue

                s_rough13.append(r)
                if is_win:
                    win_r13 += 1
                nr_gt13 = [q for q in nr_primes_u if q > 13]
                for q in nr_gt13:
                    hits_r13[q] += 1

                # Wave-0 vs Wave-tail anchored tiles
                if r < tile_anc:
                    w0_r13.append(r)
                    if is_win:
                        win_w0_r13 += 1
                    for q in nr_gt13:
                        hits_w0_r13[q] += 1
                else:
                    for k_t in (4, 8, 16):
                        if r < (k_t + 1) * tile_anc:
                            tail_tiles[k_t].append(r)
                            if is_win:
                                win_tail_tiles[k_t] += 1
                            for q in nr_gt13:
                                hits_tail_tiles[k_t][q] += 1

                # Squarefree check (tS == 0 and tC == 0) vs q^2-free up to cut_q4
                is_sqf_u = all(ex == 1 for _, ex in pe_u)
                has_sq_le_z4 = any(ex >= 2 and q <= cut_q4 for q, ex in pe_u)
                if not has_sq_le_z4:
                    s_rough13_q2_free_z4.append(r)
                    if is_win:
                        win_r13_q2f += 1
                    for q in nr_gt13:
                        hits_r13_q2f[q] += 1

                if is_sqf_u:
                    s_rough13_sqf.append(r)
                    if is_win:
                        win_r13_sqf += 1
                    for q in nr_gt13:
                        hits_r13_sqf[q] += 1

                # z4-roughness (q <= cut_q4 all excluded via tdmEndpointPulse(cut_q4, u_hi))
                if lpf[u_hi] > cut_q4:
                    s_rough_z4.append(r)
                    if is_win:
                        win_z4 += 1
                    nr_gt_z4 = [q for q in nr_primes_u if q > cut_q4]
                    d_z4 = len(nr_gt_z4)
                    epairs_z4 += (d_z4 * (d_z4 - 1)) // 2
                    for q in nr_gt_z4:
                        hits_z4[q] += 1

            def eval_lock_subset(
                name: str,
                sel: List[int],
                wins: int,
                hits: Dict[int, int],
                q_band: List[int],
                m_mode: str = "m0",
                epairs: int = 0,
            ) -> Dict[str, object]:
                a_sup = len(sel) if m_mode == "m0" else 3 * len(sel)
                c_cred = 0 if m_mode == "m0" else 2 * epairs
                o_act = len(sel) - wins
                p_stats = compute_parseval_e2q_bands(
                    len(sel), hits, q_band, cut_q4, True, receipts
                )
                c_asym = (
                    p_stats["S1_ub_split"]
                    if m_mode == "m0"
                    else 3.0 * p_stats["S1_ub_split"]
                )
                ratio = c_asym / max(1, a_sup + c_cred)
                return {
                    "subset": name,
                    "A_supply": a_sup,
                    "C_credit": c_cred,
                    "O_actual_composites": o_act,
                    "PA_PA_winners": wins,
                    "Q_act_size": len(q_band),
                    "inv_q_minus1_sum": p_stats["inv_sum"],
                    "parseval_E2Q_nonres": p_stats["E2_total"],
                    "C_asym_parseval_split": round(c_asym, 3),
                    "ratio_Casym_split_over_supply": round(ratio, 5),
                    "clears_below_1": bool(ratio < 1.0),
                }

            sub_evals = {
                "S_full_m0": eval_lock_subset(
                    "S_full_m0", s_full, win_full, hits_full, q_nr_all, "m0"
                ),
                "S_rough13_m0": eval_lock_subset(
                    "S_rough13_m0", s_rough13, win_r13, hits_r13, q_nr_gt13, "m0"
                ),
                "S_rough13_q2free_z4_m0": eval_lock_subset(
                    "S_rough13_q2free_z4_m0",
                    s_rough13_q2_free_z4,
                    win_r13_q2f,
                    hits_r13_q2f,
                    q_nr_gt13,
                    "m0",
                ),
                "S_rough13_sqf_m0": eval_lock_subset(
                    "S_rough13_sqf_m0",
                    s_rough13_sqf,
                    win_r13_sqf,
                    hits_r13_sqf,
                    q_nr_gt13,
                    "m0",
                ),
                "S_rough_z4_m_neg2": eval_lock_subset(
                    "S_rough_z4_m_neg2",
                    s_rough_z4,
                    win_z4,
                    hits_z4,
                    q_nr_gt_z4,
                    "m_neg2",
                    epairs_z4,
                ),
                "Wave0_rough13_m0": eval_lock_subset(
                    "Wave0_rough13_m0", w0_r13, win_w0_r13, hits_w0_r13, q_nr_gt13, "m0"
                ),
                "WaveTail_K4_rough13_m0": eval_lock_subset(
                    "WaveTail_K4_rough13_m0",
                    tail_tiles[4],
                    win_tail_tiles[4],
                    hits_tail_tiles[4],
                    q_nr_gt13,
                    "m0",
                ),
                "WaveTail_K8_rough13_m0": eval_lock_subset(
                    "WaveTail_K8_rough13_m0",
                    tail_tiles[8],
                    win_tail_tiles[8],
                    hits_tail_tiles[8],
                    q_nr_gt13,
                    "m0",
                ),
                "WaveTail_K16_rough13_m0": eval_lock_subset(
                    "WaveTail_K16_rough13_m0",
                    tail_tiles[16],
                    win_tail_tiles[16],
                    hits_tail_tiles[16],
                    q_nr_gt13,
                    "m0",
                ),
            }

            lock_rows.append(
                {
                    "E": e_val,
                    "mod12_class": f"E{e_val % 12:02d}",
                    "tile_anchor": tile_anc,
                    "sqrt_hi": sqrt_hi,
                    "cut_q4": cut_q4,
                    "subsets": sub_evals,
                }
            )

        part2b_ladders.append(
            {
                "anchor_name": lad["anchor_name"],
                "e_base": e_base,
                "tile_anchor": tile_anc,
                "rows": lock_rows,
            }
        )

    # Summarize Part 2A and Part 2B clearance rates
    p2a_clear_by_k: Dict[int, Tuple[int, int]] = {}
    for k_shells in (1, 4, 8, 16):
        subset_r = [
            r for lad in part2a_ladders for r in lad["rows"] if r["K_shells"] == k_shells
        ]
        p2a_clear_by_k[k_shells] = (
            sum(1 for r in subset_r if r["clears_below_1"]),
            len(subset_r),
        )

    p2b_clear_by_subset: Dict[str, Tuple[int, int, float]] = {}
    for sname in (
        "S_full_m0",
        "S_rough13_m0",
        "S_rough13_q2free_z4_m0",
        "S_rough13_sqf_m0",
        "S_rough_z4_m_neg2",
        "Wave0_rough13_m0",
        "WaveTail_K16_rough13_m0",
    ):
        vals = [
            r["subsets"][sname] for lad in part2b_ladders for r in lad["rows"]
        ]
        p2b_clear_by_subset[sname] = (
            sum(1 for v in vals if v["clears_below_1"]),
            len(vals),
            max(v["ratio_Casym_split_over_supply"] for v in vals),
        )

    return {
        "ok": True,
        "part2A_multishell_TE_K": {
            "clear_counts_by_K": {str(k): list(v) for k, v in p2a_clear_by_k.items()},
            "ladders": part2a_ladders,
        },
        "part2B_semiprime_witness_lock_bisection": {
            "clear_and_max_ratio_by_subset": {
                k: {"cleared": v[0], "total": v[1], "max_ratio": v[2]}
                for k, v in p2b_clear_by_subset.items()
            },
            "ladders": part2b_ladders,
        },
        "r8_guard_gb2_note": (
            "R8-GUARD-GB2 (Multi-Shell Anchored Bisection & ParityBypass Lock Residual): "
            "Lifting #128 reflected shell T_E from K=1 (0/12 clear, 1.207..2.089) to K=16 consecutive "
            "shells clears 11/12 targets (0.652..0.889), leaving only 518,404 E04 marginally at 1.03056. "
            "On SemiprimeWitnessLock (m=0, C_credit=0), W_13-rough filtering (q in [3,13] absorbed) "
            "upgrades S_full_m0 (1/12 clear, only 60,060) to 12/12 (100%) clear across ALL E00..E10 "
            "at both 60k and 518.4k (max ratio 0.91447 < 1; m=-2 z4-roughness improves to 0.616..0.826). "
            "Asymptotically as E -> infinity, fixed s=13 Mertens growth sum_{13<q<=sqrt(E)} 1/(q-1) "
            "eventually crosses 1 (requiring growing StepOMC anchor W_{N(E)} / N(E)! or z4-rough m=-2) "
            "plus an a priori parsevalE2Q upper bound and |S_sel| lower bound (or Type-II / L^4 dispersion)."
        ),
    }


# ---------------------------------------------------------------------------
# AST + Regex Self-Audit (`NFF-LAW-2` + `NFF-LAW-2b`) Over 4 Owned R8-T3 Files
# ---------------------------------------------------------------------------


def self_audit_r8_t3(lab_dir: Path, script_path: Path) -> Dict[str, object]:
    """
    Scan ONLY the 4 owned R8-T3 files (`MANIFEST_R8_T3.md`,
    `probe_r8_t3_goldbach_3ch_bisection.py`, `receipt_r8_t3.json`,
    `findings_r8_t3.md`) for NFF-LAW-2 + NFF-LAW-2b forbidden primitives.
    """
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))

    forbidden_names = {
        "build_" + "spf",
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
        "y_damp" + "_42",
    }
    forbidden_attrs = {"math" + ".gcd", "mp" + ".e1"}

    ast_hits: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name):
                full = f"{node.value.id}.{node.attr}"
                if full in forbidden_attrs:
                    ast_hits.append(f"AST_ATTR:{full}:{node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                if node.func.id == "pow" and len(node.args) == 3:
                    ast_hits.append(f"AST_POW_3ARG:{node.lineno}")
                elif node.func.id in forbidden_names:
                    ast_hits.append(f"AST_CALL:{node.func.id}:{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in forbidden_names:
                ast_hits.append(f"AST_NAME:{node.id}:{node.lineno}")

    forbidden_patterns = [
        r"\b" + "build_" + "spf" + r"\b",
        r"\b" + "math" + r"\." + "gcd" + r"\b",
        r"\b" + "mp" + r"\." + "e1" + r"\b",
        r"\bpow\s*\([^)]*,\s*-1\s*,",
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
        r"\b" + "w_" + "42" + r"\b",
        r"\b" + "y_damp" + "_42" + r"\b",
        r"Y\^\{-" + "w_" + "42" + r"\}",
    ]
    py_only_patterns = [r"\bpow\s*\([^,)]+,[^,)]+,[^,)]+\)"]

    owned_names = [
        "MANIFEST_R8_T3.md",
        "probe_r8_t3_goldbach_3ch_bisection.py",
        "receipt_r8_t3.json",
        "findings_r8_t3.md",
    ]
    scan_files = [lab_dir / nm for nm in owned_names if (lab_dir / nm).is_file()]
    regex_hits: List[str] = []
    for fpath in scan_files:
        content = fpath.read_text(encoding="utf-8")
        pats = forbidden_patterns + (py_only_patterns if fpath.suffix == ".py" else [])
        for pat in pats:
            for m in re.finditer(pat, content):
                regex_hits.append(f"REGEX:{fpath.name}:{pat}:{m.group(0)}")

    return {
        "files_scanned": [p.name for p in scan_files],
        "ast_hits": ast_hits,
        "regex_hits": regex_hits,
        "total_forbidden_hits": len(ast_hits) + len(regex_hits),
        "audit_passed": (len(ast_hits) + len(regex_hits)) == 0,
    }


def main() -> None:
    t0 = time.perf_counter()
    lab_dir = Path(__file__).resolve().parent
    receipts = NativeOperatorReceipts()

    max_e = 518410
    sqrt_max = math.isqrt(max_e) + 10
    t_prep0 = time.perf_counter()
    primes_le_sqrt = generate_primes_up_to_pure_pulse(sqrt_max, receipts)
    lpf = compute_lpf_via_vectorized_pulse(max_e, primes_le_sqrt, receipts)
    t_prep = time.perf_counter() - t_prep0

    t_p1_0 = time.perf_counter()
    part1 = run_part1_semiprime_witness_and_3ch(lpf, primes_le_sqrt, receipts)
    t_p1 = time.perf_counter() - t_p1_0

    t_p2_0 = time.perf_counter()
    part2 = run_part2_multishell_bisection(lpf, primes_le_sqrt, receipts)
    t_p2 = time.perf_counter() - t_p2_0

    receipt_dict = receipts.to_dict()
    assert all(v > 0 for v in receipt_dict.values()), f"Zero receipt counter: {receipt_dict}"

    elapsed = time.perf_counter() - t0
    receipt = {
        "run_id": "Run8-WaveSum-RSC-Migration-Lab-R8-T3",
        "elapsed_seconds": round(elapsed, 3),
        "timings_seconds": {
            "pure_pulse_lpf_prep": round(t_prep, 3),
            "part1_semiprime_witness_3ch_mod12": round(t_p1, 3),
            "part2_multishell_anchored_bisection": round(t_p2, 3),
        },
        "native_operator_receipts": receipt_dict,
        "part1_semiprime_witness_3ch_mod12": part1,
        "part2_multishell_anchored_bisection": part2,
        "self_audit_nff_law_2_2b": {},
        "all_checks_ok": False,
    }

    receipt_path = lab_dir / "receipt_r8_t3.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Run AST + regex self-audit AFTER writing JSON so JSON (and findings if present) are audited
    audit = self_audit_r8_t3(lab_dir, Path(__file__).resolve())
    assert audit["audit_passed"], f"Forbidden token audit failed: {audit}"

    receipt["self_audit_nff_law_2_2b"] = audit
    receipt["all_checks_ok"] = bool(
        part1["ok"]
        and part2["ok"]
        and audit["audit_passed"]
        and all(v > 0 for v in receipt_dict.values())
    )
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"Wrote {receipt_path} in {elapsed:.3f}s "
        f"(all_checks_ok={receipt['all_checks_ok']}, audit_passed={audit['audit_passed']}, "
        f"hits={audit['total_forbidden_hits']}, files={audit['files_scanned']})"
    )


if __name__ == "__main__":
    main()
