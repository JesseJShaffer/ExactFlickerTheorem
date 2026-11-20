#!/usr/bin/env python3
"""
Step 3 Primorial Bisection & Banded Convergence Audit (60k -> 14.84 Trillion)
Target Kernel: ExactFlickerTheorem v1.7.0 (Stages 1–8 Live, #001–#114)
Subdirectory:  research/eft_stage08_all_species_closure/

Inputs (read-only from Step 1 / Step 2):
  - step1_master_manifest.json (24 cached residual midpoints M > 30,030 up to E = 2,097,144)

Core Mathematical Mechanism Tested (Banded Combinatorial Primorial Bisection):
  Step 2 established that:
    1) On the cubic All-Species 3x3 carrier T_z(M) (z = ceil(E^(1/3))), every composite
       endpoint n = d*u has d > z and u <= E/d < z^2, so u is prime iff gcd(u, P_z) == 1.
       Both C_L + C_U and CC_z depend strictly on P_z-roughness (zero prime oracle > sqrt(E)).
    2) Fixed-wheel Track 3 (W_6, W_7) and flat order-2 Bonferroni (U_B2) fail under scale
       drift, and flat order-4/5 Bonferroni (B5 - U_B4) hits its lambda = 1.45 wall near
       s = 10..11 (E ~ 10^10..10^11).

  Step 3 partitions the post-primorial tail primes (p_s, z] into disjoint ordered bands
  I_1, ..., I_r with exact rational local mass lambda_j = sum_{q in I_j} nu_q(E)/q <= 1/2:
    * Exact Pointwise Banded Upper Indicator (>= 1[all m_j = 0]):
        U_band(x) = prod_{j=1}^r U_{2k}(m_j(x))
    * Exact Pointwise Banded Lower Indicator (<= 1[all m_j = 0]):
        L_band(x) = 1 - sum_{i=1}^r (1 - L_{2l+1}(m_i(x))) * prod_{j < i} U_{2k}(m_j(x))
  Because (d, u) with d > z has gcd(d, P_z) = 1, the cofactor pair (u, E - d*u) shares the
  EXACT base-primorial survival and per-band hit vector m_j of chord (L, U)!

Audits Three Coupled Pillars (100% pure int / fractions.Fraction, zero floats):
  Part A — Full-Carrier Audit on all 24 cached Step 1/2 midpoints (60k -> 2.09M):
           Flat (B5 - U4) vs Banded (L_band - U_band) + TrackBC curved credit L_CC.
  Part B — High-Scale Primorial Bisection Anchor Probes (s = 6..12, 60k -> 14.84 Trillion):
           Exact zero-approximation W_7 = 510,510 (255,255 odd chords) primorial blocks
           on the worst-case odd-coprime E_R4 target E_s = 2*W_s + 4 (coprime to all odd
           primes <= p_s). Deterministic 64-bit Miller-Rabin is used ONLY for ground-truth
           PP_z / CC_z verification, NEVER inside any bound.
  Part C — Exact Algebraic CRT Divisor-Support vs GUARD-44 Quotient-Locked Residual Audit:
           Computes exact naive CRT triangle-inequality remainder sum_{d in D} 2^{omega(d)}
           and D_max vs actual pointwise banded residual, isolating the exact Step 4 target.

Hardware & Rigor Guardrails (S1-Dextop):
- Pure int / fractions.Fraction arithmetic throughout (zero IEEE-754 floats, zero math.log).
- Parallel workers capped strictly at <= 6 cores; RAM footprint < 384 MB.
- Atomic restartable checkpointing (checkpoints/step3_state.json) + SHA-256 manifests.
"""
from __future__ import annotations

import argparse
from array import array
import csv
from fractions import Fraction
import hashlib
import json
import logging
import math
from multiprocessing import Pool
import os
from pathlib import Path
import time
from typing import Dict, List, Optional, Tuple

PRIMORIAL_ANCHORS_FULL: Tuple[Tuple[int, int, int], ...] = (
    (6,  13,            30_030),
    (7,  17,           510_510),
    (8,  19,         9_699_690),
    (9,  23,       223_092_870),
    (10, 29,     6_469_693_230),
    (11, 31,   200_560_490_130),
    (12, 37, 7_420_738_134_810),
)

PRIMORIALS_ODD_ASC: Tuple[Tuple[int, int], ...] = (
    (3, 3),
    (5, 15),
    (7, 105),
    (11, 1155),
    (13, 15015),
    (17, 255255),
)

_GLOBAL_SPF_ODD: Optional[array] = None
_GLOBAL_PRIMES_ROOT: Optional[Tuple[int, ...]] = None


def ceil_cbrt_exact(n: int) -> int:
    if n <= 0:
        return 0
    lo, hi = 1, 2
    while hi * hi * hi < n:
        hi <<= 1
    while lo < hi:
        mid = (lo + hi) >> 1
        if mid * mid * mid >= n:
            hi = mid
        else:
            lo = mid + 1
    assert (lo - 1) ** 3 < n <= lo ** 3
    return lo


def frac_to_fixed_str(num: int, den: int, decimals: int = 4) -> str:
    if den == 0:
        return "N/A"
    neg = (num < 0) ^ (den < 0)
    a, b = abs(num), abs(den)
    scale = 10 ** decimals
    scaled = (a * scale * 2 + b) // (2 * b)
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and (whole != 0 or frac != 0) else ""
    return f"{sign}{whole}.{frac:0{decimals}d}"


def int_sci_str(n: int) -> str:
    """Pure integer scientific notation string (zero float overflow)."""
    if n == 0:
        return "0"
    s = str(abs(n))
    exp = len(s) - 1
    mant = f"{s[0]}.{s[1:4].ljust(3, '0')}" if exp >= 3 else s
    sign = "-" if n < 0 else ""
    return f"{sign}{mant}e+{exp}" if exp >= 6 else f"{sign}{n:,}"


def sieve_primes_up_to(limit: int) -> List[int]:
    if limit < 2:
        return []
    s = bytearray(b"\x01") * (limit + 1)
    s[0] = s[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if s[i]:
            s[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i in range(2, limit + 1) if s[i]]


def build_odd_spf(limit: int) -> array:
    size = (limit >> 1) + 1
    spf = array("I", (2 * i + 1 for i in range(size)))
    spf[0] = 1
    root = math.isqrt(limit)
    for p in range(3, root + 1, 2):
        if spf[p >> 1] == p:
            for idx in range((p * p) >> 1, size, p):
                if spf[idx] == (2 * idx + 1):
                    spf[idx] = p
    return spf


def is_prime_det64(n: int) -> bool:
    """Deterministic Miller-Rabin for all n < 3.317e24 (audit ground truth ONLY)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def build_rational_bands(
    tail_primes: List[int], E: int, lam_cap: Fraction
) -> List[Tuple[List[int], Fraction]]:
    """Greedy pure-Fraction partition of tail_primes into disjoint bands with sum nu_q/q <= lam_cap."""
    bands: List[Tuple[List[int], Fraction]] = []
    cur: List[int] = []
    cur_lam = Fraction(0, 1)
    for q in tail_primes:
        nu = 1 if (E % q == 0) else 2
        w = Fraction(nu, q)
        if cur and cur_lam + w > lam_cap:
            bands.append((cur, cur_lam))
            cur = [q]
            cur_lam = w
        else:
            cur.append(q)
            cur_lam += w
    if cur:
        bands.append((cur, cur_lam))
    return bands


def alt_binom_poly(m: int, order: int) -> int:
    s = 0
    lim = m if m < order else order
    for t in range(lim + 1):
        c = math.comb(m, t)
        if (t & 1) == 0:
            s += c
        else:
            s -= c
    return s


def _init_partA_worker(spf_odd: array, primes_root: Tuple[int, ...]) -> None:
    global _GLOBAL_SPF_ODD, _GLOBAL_PRIMES_ROOT
    _GLOBAL_SPF_ODD = spf_odd
    _GLOBAL_PRIMES_ROOT = primes_root


def _audit_partA_midpoint(args: Tuple[Dict[str, object], int, int, int]) -> Dict[str, object]:
    """Full-interval Part A audit on one cached Step 1 midpoint (zero prime oracle > sqrt(E))."""
    row, lam_num, lam_den, cc_k_limit = args
    assert _GLOBAL_SPF_ODD is not None
    assert _GLOBAL_PRIMES_ROOT is not None
    spf_odd = _GLOBAL_SPF_ODD
    primes_root = _GLOBAL_PRIMES_ROOT
    lam_cap = Fraction(lam_num, lam_den)

    M = int(row["M"])
    E = int(row["E"])
    lane = str(row["lane"])
    tag = str(row["tag"])
    T_z_step1 = int(row["T_z"])
    CL_CU_step1 = int(row["CL_plus_CU"])
    CC_z_step1 = int(row["CC_z"])

    z = ceil_cbrt_exact(E)
    L_lo = (z + 1) | 1
    L_hi = M if (M & 1) == 1 else (M - 1)
    N_odds = (L_hi - L_lo) // 2 + 1

    p_s = 3
    for p_cand, w_cand in PRIMORIALS_ODD_ASC:
        if w_cand <= N_odds and p_cand <= z:
            p_s = p_cand

    base_primes = [p for p in primes_root if 3 <= p <= p_s]
    tail_primes = [p for p in primes_root if p_s < p <= z]
    bands = build_rational_bands(tail_primes, E, lam_cap)
    n_bands = len(bands)
    lam_total = sum((b[1] for b in bands), Fraction(0, 1))

    surv = bytearray(b"\x01") * N_odds
    for p in base_primes:
        inv2 = (p + 1) // 2
        i0 = ((-L_lo) * inv2) % p
        surv[i0 : N_odds : p] = b"\x00" * ((N_odds - 1 - i0) // p + 1)
        i1 = ((E - L_lo) * inv2) % p
        if i1 != i0:
            surv[i1 : N_odds : p] = b"\x00" * ((N_odds - 1 - i1) // p + 1)

    surv_idx = [i for i, v in enumerate(surv) if v]
    S0 = len(surv_idx)
    idx_to_pos = {i: pos for pos, i in enumerate(surv_idx)}
    m_bands = [[0] * S0 for _ in range(n_bands)]
    m_flat = [0] * S0

    for b_i, (b_primes, _) in enumerate(bands):
        mb = m_bands[b_i]
        for q in b_primes:
            inv2 = (q + 1) // 2
            i0 = ((-L_lo) * inv2) % q
            for i in range(i0, N_odds, q):
                if surv[i]:
                    pos = idx_to_pos[i]
                    mb[pos] += 1
                    m_flat[pos] += 1
            i1 = ((E - L_lo) * inv2) % q
            if i1 != i0:
                for i in range(i1, N_odds, q):
                    if surv[i]:
                        pos = idx_to_pos[i]
                        mb[pos] += 1
                        m_flat[pos] += 1

    T_z_exact = 0
    B5_flat_T = 0
    L_band_34_T = 0
    L_band_54_T = 0
    U_band_4_T = 0
    for pos in range(S0):
        mf = m_flat[pos]
        B5_flat_T += alt_binom_poly(mf, 5)
        u_prod = 1
        l34_sum = 0
        l54_sum = 0
        for b_i in range(n_bands):
            mj = m_bands[b_i][pos]
            l34_sum += (1 - alt_binom_poly(mj, 3)) * u_prod
            l54_sum += (1 - alt_binom_poly(mj, 5)) * u_prod
            u_prod *= alt_binom_poly(mj, 4)
        L_band_34_T += (1 - l34_sum)
        L_band_54_T += (1 - l54_sum)
        U_band_4_T += u_prod
        if mf == 0:
            T_z_exact += 1

    assert T_z_exact == T_z_step1
    assert B5_flat_T <= T_z_exact
    assert L_band_34_T <= T_z_exact <= U_band_4_T
    assert L_band_54_T <= T_z_exact <= U_band_4_T

    root_M = math.isqrt(M)
    root_E_hi = math.isqrt(E - z - 1)
    D_lo = [d for d in primes_root if z < d <= root_M]
    D_hi = [d for d in primes_root if z < d <= root_E_hi]

    CL_exact = CU_exact = 0
    U_flat4_cof = U_band4_cof = U_band2_cof = 0

    for d in D_lo:
        u_lo = d | 1
        u_hi = M // d
        if (u_hi & 1) == 0:
            u_hi -= 1
        for u in range(u_lo, u_hi + 1, 2):
            L = d * u
            i = (L - L_lo) >> 1
            if 0 <= i < N_odds and surv[i]:
                pos = idx_to_pos[i]
                mf = m_flat[pos]
                if mf == 0:
                    CL_exact += 1
                U_flat4_cof += alt_binom_poly(mf, 4)
                ub4 = ub2 = 1
                for b_i in range(n_bands):
                    mj = m_bands[b_i][pos]
                    ub4 *= alt_binom_poly(mj, 4)
                    ub2 *= alt_binom_poly(mj, 2)
                U_band4_cof += ub4
                U_band2_cof += ub2

    for d in D_hi:
        u_lo = max(d, (M + d - 1) // d) | 1
        u_hi = (E - z - 1) // d
        if (u_hi & 1) == 0:
            u_hi -= 1
        for u in range(u_lo, u_hi + 1, 2):
            U = d * u
            L = E - U
            i = (L - L_lo) >> 1
            if 0 <= i < N_odds and surv[i]:
                pos = idx_to_pos[i]
                mf = m_flat[pos]
                if mf == 0:
                    CU_exact += 1
                U_flat4_cof += alt_binom_poly(mf, 4)
                ub4 = ub2 = 1
                for b_i in range(n_bands):
                    mj = m_bands[b_i][pos]
                    ub4 *= alt_binom_poly(mj, 4)
                    ub2 *= alt_binom_poly(mj, 2)
                U_band4_cof += ub4
                U_band2_cof += ub2

    assert CL_exact + CU_exact == CL_CU_step1
    assert CL_CU_step1 <= U_band4_cof <= U_band2_cof
    assert CL_CU_step1 <= U_flat4_cof

    K_cc = min(cc_k_limit, len(D_lo))
    L_CC_k = 0
    for l_p in D_lo[:K_cc]:
        v_lo = l_p | 1
        v_hi = M // l_p
        if (v_hi & 1) == 0:
            v_hi -= 1
        if v_hi < v_lo:
            continue
        for d_p in D_hi[:K_cc]:
            v_max = min(v_hi, (E - d_p * d_p) // l_p)
            if v_max < v_lo:
                continue
            if l_p == d_p:
                if E % l_p != 0:
                    continue
                for v in range(v_lo, v_max + 1, 2):
                    u = (E - l_p * v) // d_p
                    if u >= d_p and spf_odd[v >> 1] > z and spf_odd[u >> 1] > z:
                        L_CC_k += 1
            else:
                inv_l = pow(l_p, -1, d_p)
                r0 = (E * inv_l) % d_p
                inv2 = (d_p + 1) // 2
                k0 = ((r0 - v_lo) * inv2) % d_p
                v_start = v_lo + 2 * k0
                for v in range(v_start, v_max + 1, 2 * d_p):
                    u = (E - l_p * v) // d_p
                    if u >= d_p and spf_odd[v >> 1] > z and spf_odd[u >> 1] > z:
                        L_CC_k += 1

    assert L_CC_k <= CC_z_step1
    PP_z_exact = T_z_exact - CL_CU_step1 + CC_z_step1
    exact_zero_cc = T_z_exact - CL_CU_step1

    m_flat_54 = B5_flat_T - U_flat4_cof
    m_band_34 = L_band_34_T - U_band4_cof
    m_band_54 = L_band_54_T - U_band4_cof
    m_band_54_cc = L_band_54_T + L_CC_k - U_band4_cof
    m_band_52 = L_band_54_T - U_band2_cof

    assert m_flat_54 <= PP_z_exact
    assert m_band_34 <= PP_z_exact
    assert m_band_54 <= PP_z_exact
    assert m_band_54_cc <= PP_z_exact
    assert m_band_52 <= PP_z_exact

    return {
        "M": M,
        "E": E,
        "tag": tag,
        "lane": lane,
        "z_cubic": z,
        "p_s_cascade": p_s,
        "n_bands": n_bands,
        "lam_total_str": frac_to_fixed_str(lam_total.numerator, lam_total.denominator, 4),
        "T_z": T_z_exact,
        "CL_plus_CU": CL_CU_step1,
        "CC_z": CC_z_step1,
        "PP_z": PP_z_exact,
        "exact_zero_cc_floor": exact_zero_cc,
        "B5_flat_T": B5_flat_T,
        "U_flat4_cof": U_flat4_cof,
        "L_band_34_T": L_band_34_T,
        "L_band_54_T": L_band_54_T,
        "U_band4_cof": U_band4_cof,
        "U_band2_cof": U_band2_cof,
        "L_CC_k": L_CC_k,
        "margin_flat_54_noCC": m_flat_54,
        "margin_band_34_noCC": m_band_34,
        "margin_band_54_noCC": m_band_54,
        "margin_band_54_withCC": m_band_54_cc,
        "margin_band_52_noCC": m_band_52,
        "ratio_U_band4_over_L_band54": frac_to_fixed_str(U_band4_cof, L_band_54_T, 4),
        "ratio_U_flat4_over_B5_flat": frac_to_fixed_str(U_flat4_cof, B5_flat_T, 4),
        "banded_slack_vs_exact_noCC": exact_zero_cc - m_band_54,
    }


def _audit_partB_primorial_anchor(
    args: Tuple[int, int, int, int, int, int]
) -> Dict[str, object]:
    """
    Part B & C High-Scale Primorial Bisection Probe (s = 6..12, 60k -> 14.84 Trillion):
    Evaluates one exact primorial-synchronized block (W_7 = 510,510 -> 255,255 odd chords,
    or full interval at s = 6) on the worst-case odd-coprime E_R4 target E_s = 2*W_s + 4.
    Also computes Part C exact naive CRT triangle-inequality divisor budget vs actual residual.
    """
    s_idx, p_s, W_s, block_odds_req, lam_num, lam_den = args
    t0 = time.perf_counter()
    lam_cap = Fraction(lam_num, lam_den)

    E = 2 * W_s + 4
    M = E // 2
    z = ceil_cbrt_exact(E)
    root_E = math.isqrt(E)

    primes_root = sieve_primes_up_to(root_E)
    base_primes = [p for p in primes_root if 3 <= p <= p_s]
    tail_primes = [p for p in primes_root if p_s < p <= z]
    D_primes = [d for d in primes_root if z < d <= root_E]
    bands = build_rational_bands(tail_primes, E, lam_cap)
    n_bands = len(bands)
    lam_total = sum((b[1] for b in bands), Fraction(0, 1))

    L_min_valid = (z + 1) | 1
    L_max_valid = M if (M & 1) == 1 else (M - 1)
    max_possible_odds = (L_max_valid - L_min_valid) // 2 + 1
    if max_possible_odds <= block_odds_req:
        L_start = L_min_valid
        block_odds = max_possible_odds
        block_scope = "Full_Interval"
    else:
        L_start = (M // 2) | 1
        block_odds = block_odds_req
        if L_start + 2 * (block_odds - 1) > L_max_valid:
            L_start = (L_max_valid - 2 * (block_odds - 1)) | 1
        block_scope = f"Exact_W7_Block({block_odds}_odds)"

    L_end = L_start + 2 * (block_odds - 1)
    U_lo_blk = E - L_end
    U_hi_blk = E - L_start

    surv = bytearray(b"\x01") * block_odds
    for p in base_primes:
        inv2 = (p + 1) // 2
        i0 = ((-L_start) * inv2) % p
        surv[i0 : block_odds : p] = b"\x00" * ((block_odds - 1 - i0) // p + 1)
        i1 = ((E - L_start) * inv2) % p
        if i1 != i0:
            surv[i1 : block_odds : p] = b"\x00" * ((block_odds - 1 - i1) // p + 1)

    surv_idx = [i for i, v in enumerate(surv) if v]
    S0 = len(surv_idx)
    idx_to_pos = {i: pos for pos, i in enumerate(surv_idx)}
    m_bands = [[0] * S0 for _ in range(n_bands)]
    m_flat = [0] * S0

    for b_i, (b_primes, _) in enumerate(bands):
        mb = m_bands[b_i]
        for q in b_primes:
            inv2 = (q + 1) // 2
            i0 = ((-L_start) * inv2) % q
            for i in range(i0, block_odds, q):
                if surv[i]:
                    pos = idx_to_pos[i]
                    mb[pos] += 1
                    m_flat[pos] += 1
            i1 = ((E - L_start) * inv2) % q
            if i1 != i0:
                for i in range(i1, block_odds, q):
                    if surv[i]:
                        pos = idx_to_pos[i]
                        mb[pos] += 1
                        m_flat[pos] += 1

    T_z = B5_flat_T = U4_flat_T = L_band_34_T = L_band_54_T = U_band_4_T = 0
    PP_z_gt = CL_gt = CU_gt = CC_gt = 0
    for pos, i in enumerate(surv_idx):
        mf = m_flat[pos]
        B5_flat_T += alt_binom_poly(mf, 5)
        U4_flat_T += alt_binom_poly(mf, 4)
        u_prod = 1
        l34_sum = 0
        l54_sum = 0
        for b_i in range(n_bands):
            mj = m_bands[b_i][pos]
            l34_sum += (1 - alt_binom_poly(mj, 3)) * u_prod
            l54_sum += (1 - alt_binom_poly(mj, 5)) * u_prod
            u_prod *= alt_binom_poly(mj, 4)
        L_band_34_T += (1 - l34_sum)
        L_band_54_T += (1 - l54_sum)
        U_band_4_T += u_prod
        if mf == 0:
            T_z += 1
            L = L_start + 2 * i
            U = E - L
            pL = is_prime_det64(L)
            pU = is_prime_det64(U)
            if pL and pU:
                PP_z_gt += 1
            if not pL:
                CL_gt += 1
            if not pU:
                CU_gt += 1
            if (not pL) and (not pU):
                CC_gt += 1

    assert B5_flat_T <= T_z <= U4_flat_T
    assert L_band_34_T <= T_z <= U_band_4_T
    assert L_band_54_T <= T_z <= U_band_4_T
    assert T_z - (CL_gt + CU_gt) + CC_gt == PP_z_gt

    CL_cof = CU_cof = 0
    U_flat4_cof = U_band4_cof = U_band2_cof = 0

    for d in D_primes:
        if d * d > L_end:
            break
        u_lo = max(d, (L_start + d - 1) // d) | 1
        u_hi = L_end // d
        if (u_hi & 1) == 0:
            u_hi -= 1
        for u in range(u_lo, u_hi + 1, 2):
            i = (d * u - L_start) >> 1
            if surv[i]:
                pos = idx_to_pos[i]
                mf = m_flat[pos]
                if mf == 0:
                    CL_cof += 1
                U_flat4_cof += alt_binom_poly(mf, 4)
                ub4 = ub2 = 1
                for b_i in range(n_bands):
                    mj = m_bands[b_i][pos]
                    ub4 *= alt_binom_poly(mj, 4)
                    ub2 *= alt_binom_poly(mj, 2)
                U_band4_cof += ub4
                U_band2_cof += ub2

    for d in D_primes:
        if d * d > U_hi_blk:
            break
        u_lo = max(d, (U_lo_blk + d - 1) // d) | 1
        u_hi = U_hi_blk // d
        if (u_hi & 1) == 0:
            u_hi -= 1
        for u in range(u_lo, u_hi + 1, 2):
            U = d * u
            i = (E - U - L_start) >> 1
            if surv[i]:
                pos = idx_to_pos[i]
                mf = m_flat[pos]
                if mf == 0:
                    CU_cof += 1
                U_flat4_cof += alt_binom_poly(mf, 4)
                ub4 = ub2 = 1
                for b_i in range(n_bands):
                    mj = m_bands[b_i][pos]
                    ub4 *= alt_binom_poly(mj, 4)
                    ub2 *= alt_binom_poly(mj, 2)
                U_band4_cof += ub4
                U_band2_cof += ub2

    assert CL_cof == CL_gt and CU_cof == CU_gt, (
        f"Zero-oracle cofactor mismatch at s={s_idx}: ({CL_cof},{CU_cof}) != ({CL_gt},{CU_gt})"
    )
    CL_CU = CL_cof + CU_cof
    assert CL_CU <= U_band4_cof <= U_band2_cof
    assert CL_CU <= U_flat4_cof

    dens_all = Fraction(1, 1)
    for q in base_primes + tail_primes:
        dens_all *= Fraction(q - (1 if (E % q == 0) else 2), q)
    ideal_block_Tz = Fraction(block_odds, 1) * dens_all
    actual_quotient_residual = abs(Fraction(T_z, 1) - ideal_block_Tz)

    nt = len(tail_primes)
    crt_rem_flat4 = sum(math.comb(nt, t) * (2 ** t) for t in range(min(nt, 4) + 1))
    crt_rem_flat5 = sum(math.comb(nt, t) * (2 ** t) for t in range(min(nt, 5) + 1))
    crt_rem_band2 = 1
    crt_rem_band4 = 1
    dmax_band2 = 1
    dmax_band4 = 1
    for bp, _ in bands:
        nj = len(bp)
        crt_rem_band2 *= sum(math.comb(nj, t) * (2 ** t) for t in range(min(nj, 2) + 1))
        crt_rem_band4 *= sum(math.comb(nj, t) * (2 ** t) for t in range(min(nj, 4) + 1))
        for q in bp[-min(nj, 2) :]:
            dmax_band2 *= q
        for q in bp[-min(nj, 4) :]:
            dmax_band4 *= q

    qr_den = 1 << (s_idx - 1)
    power_free_pct = frac_to_fixed_str(100 * (qr_den - 1), qr_den, 4)

    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    return {
        "s": s_idx,
        "p_s": p_s,
        "W_s": W_s,
        "E": E,
        "M": M,
        "z_cubic": z,
        "tail_prime_count": nt,
        "n_bands": n_bands,
        "band_sizes": [len(b[0]) for b in bands],
        "band_lambdas": [frac_to_fixed_str(b[1].numerator, b[1].denominator, 3) for b in bands],
        "lam_total_str": frac_to_fixed_str(lam_total.numerator, lam_total.denominator, 4),
        "power_free_nonQR_pct": power_free_pct,
        "block_scope": block_scope,
        "block_odds": block_odds,
        "S0_block": S0,
        "T_z": T_z,
        "CL_plus_CU": CL_CU,
        "CC_z": CC_gt,
        "PP_z": PP_z_gt,
        "exact_zero_cc_floor": T_z - CL_CU,
        "B5_flat_T": B5_flat_T,
        "U_flat4_cof": U_flat4_cof,
        "L_band_34_T": L_band_34_T,
        "L_band_54_T": L_band_54_T,
        "U_band4_T": U_band_4_T,
        "U_band4_cof": U_band4_cof,
        "U_band2_cof": U_band2_cof,
        "margin_flat_54": B5_flat_T - U_flat4_cof,
        "margin_band_34": L_band_34_T - U_band4_cof,
        "margin_band_54": L_band_54_T - U_band4_cof,
        "margin_band_52": L_band_54_T - U_band2_cof,
        "ratio_flat_U4_over_B5": frac_to_fixed_str(U_flat4_cof, B5_flat_T, 4) if B5_flat_T > 0 else "DIV_ZERO",
        "ratio_band_U4_over_L54": frac_to_fixed_str(U_band4_cof, L_band_54_T, 4),
        "ratio_band_L54_over_Tz": frac_to_fixed_str(L_band_54_T, T_z, 4),
        "ratio_band_U4cof_over_CLCU": frac_to_fixed_str(U_band4_cof, CL_CU, 4),
        "ideal_block_Tz_str": frac_to_fixed_str(ideal_block_Tz.numerator, ideal_block_Tz.denominator, 2),
        "actual_quotient_residual_str": frac_to_fixed_str(
            actual_quotient_residual.numerator, actual_quotient_residual.denominator, 2
        ),
        "naive_crt_rem_flat4_str": int_sci_str(crt_rem_flat4),
        "naive_crt_rem_flat5_str": int_sci_str(crt_rem_flat5),
        "naive_crt_rem_band2_str": int_sci_str(crt_rem_band2),
        "naive_crt_rem_band4_str": int_sci_str(crt_rem_band4),
        "naive_crt_dmax_band2_str": int_sci_str(dmax_band2),
        "naive_crt_dmax_band4_str": int_sci_str(dmax_band4),
        "naive_crt_band2_lt_full_Tz": crt_rem_band2 < int(Fraction(M // 2, 1) * dens_all),
        "elapsed_ms": elapsed_ms,
    }


def load_checkpoint(ckpt_path: Path) -> Dict[str, object]:
    if ckpt_path.is_file():
        return json.loads(ckpt_path.read_text(encoding="utf-8"))
    return {"partA_midpoints": {}, "partB_anchors": {}}


def save_checkpoint(ckpt_path: Path, state: Dict[str, object]) -> None:
    tmp = ckpt_path.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
    tmp.replace(ckpt_path)


def run_step3(
    manifest_path: Path,
    out_root: Path,
    workers: int,
    max_s: int,
    block_odds: int,
    lam_num: int,
    lam_den: int,
    cc_k_limit: int,
    force_recompute: bool,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    workers = max(1, min(6, workers, os.cpu_count() or 1))
    ckpt_dir = out_root / "checkpoints"
    log_dir = out_root / "logs"
    for d in (ckpt_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    logger = logging.getLogger("Step3_Banded_Bisection")
    logger.setLevel(logging.INFO)
    logger.handlers.clear()
    fh = logging.FileHandler(log_dir / "step3_banded_bisection.log", mode="a", encoding="utf-8")
    sh = logging.StreamHandler()
    fmt = logging.Formatter("%(asctime)s | %(levelname)s | %(message)s")
    fh.setFormatter(fmt)
    sh.setFormatter(fmt)
    logger.addHandler(fh)
    logger.addHandler(sh)

    step1_manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    midpoints: List[Dict[str, object]] = list(step1_manifest["space2_midpoints"])
    anchors = [a for a in PRIMORIAL_ANCHORS_FULL if a[0] <= max_s]

    logger.info(
        "Initializing Step 3 Banded Primorial Bisection: %d Part-A midpoints + %d Part-B anchors (s=6..%d), lam_cap=%d/%d, workers=%d",
        len(midpoints), len(anchors), max_s, lam_num, lam_den, workers,
    )

    ckpt_path = ckpt_dir / "step3_state.json"
    ckpt = {"partA_midpoints": {}, "partB_anchors": {}} if force_recompute else load_checkpoint(ckpt_path)
    done_A: Dict[str, Dict[str, object]] = dict(ckpt.get("partA_midpoints", {}))
    done_B: Dict[str, Dict[str, object]] = dict(ckpt.get("partB_anchors", {}))

    pending_A = [(r, lam_num, lam_den, cc_k_limit) for r in midpoints if str(r["M"]) not in done_A]
    logger.info("Part A (Full-Interval 60k..2.09M): %d total (%d pending, %d cached).", len(midpoints), len(pending_A), len(done_A))
    if pending_A:
        max_e_A = max(int(r["E"]) for r in midpoints)
        spf_odd = build_odd_spf(max_e_A + 16)
        root_lim = math.isqrt(max_e_A) + 1
        primes_root = tuple([2] + [p for p in range(3, root_lim + 1, 2) if spf_odd[p >> 1] == p])
        with Pool(processes=workers, initializer=_init_partA_worker, initargs=(spf_odd, primes_root)) as pool:
            for res in pool.imap_unordered(_audit_partA_midpoint, pending_A):
                done_A[str(res["M"])] = res
                ckpt["partA_midpoints"] = done_A
                save_checkpoint(ckpt_path, ckpt)
                logger.info(
                    "Part A M=%d (E=%d, %s, bands=%d): Flat(B5-U4)=%+d | Band(l5,u4-U4)=%+d (slack=%d) | Band+CC=%+d",
                    res["M"], res["E"], res["lane"], res["n_bands"],
                    res["margin_flat_54_noCC"], res["margin_band_54_noCC"],
                    res["banded_slack_vs_exact_noCC"], res["margin_band_54_withCC"],
                )

    ordered_A = [done_A[str(r["M"])] for r in midpoints]

    pending_B = [
        (s_i, p_s, W_s, block_odds, lam_num, lam_den)
        for s_i, p_s, W_s in anchors
        if str(s_i) not in done_B
    ]
    logger.info("Part B (Primorial Anchors s=6..%d): %d total (%d pending, %d cached).", max_s, len(anchors), len(pending_B), len(done_B))
    if pending_B:
        with Pool(processes=min(workers, len(pending_B))) as pool:
            for res_b in pool.imap_unordered(_audit_partB_primorial_anchor, pending_B):
                done_B[str(res_b["s"])] = res_b
                ckpt["partB_anchors"] = done_B
                save_checkpoint(ckpt_path, ckpt)
                logger.info(
                    "Part B s=%d (E=%s, z=%d, bands=%d, %dms): Exact=%+d | FLAT(B5-U4)=%+d | BAND(l5,u4-U4)=%+d | BAND(l3,u4-U4)=%+d",
                    res_b["s"], f"{res_b['E']:,}", res_b["z_cubic"], res_b["n_bands"], res_b["elapsed_ms"],
                    res_b["exact_zero_cc_floor"], res_b["margin_flat_54"],
                    res_b["margin_band_54"], res_b["margin_band_34"],
                )

    ordered_B = [done_B[str(a[0])] for a in anchors]

    csv_A_path = out_root / "step3_partA_full_midpoints.csv"
    with csv_A_path.open("w", newline="", encoding="utf-8") as cf:
        w = csv.DictWriter(cf, fieldnames=list(ordered_A[0].keys()))
        w.writeheader()
        w.writerows(ordered_A)

    csv_B_path = out_root / "step3_partB_primorial_anchors.csv"
    flat_B_rows = []
    for r in ordered_B:
        row_copy = dict(r)
        row_copy["band_sizes"] = ";".join(str(x) for x in r["band_sizes"])
        row_copy["band_lambdas"] = ";".join(str(x) for x in r["band_lambdas"])
        flat_B_rows.append(row_copy)
    with csv_B_path.open("w", newline="", encoding="utf-8") as cf:
        w = csv.DictWriter(cf, fieldnames=list(flat_B_rows[0].keys()))
        w.writeheader()
        w.writerows(flat_B_rows)

    sha_A = hashlib.sha256(csv_A_path.read_bytes()).hexdigest()
    sha_B = hashlib.sha256(csv_B_path.read_bytes()).hexdigest()
    elapsed_ms = int((time.perf_counter() - t0) * 1000)

    flat_B_fails = [r["s"] for r in ordered_B if r["margin_flat_54"] <= 0]
    band34_B_fails = [r["s"] for r in ordered_B if r["margin_band_34"] <= 0]
    band54_B_fails = [r["s"] for r in ordered_B if r["margin_band_54"] <= 0]
    band52_B_fails = [r["s"] for r in ordered_B if r["margin_band_52"] <= 0]

    manifest = {
        "project": "ExactFlickerTheorem_v1.7.0_Stage08_Step3_Banded_Bisection",
        "step": "Step_3_Primorial_Bisection_Banded_Convergence_And_GUARD44_Audit",
        "lam_cap": f"{lam_num}/{lam_den}",
        "max_s": max_s,
        "block_odds": block_odds,
        "cc_k_limit": cc_k_limit,
        "workers_used": workers,
        "elapsed_ms": elapsed_ms,
        "csv_partA": {"file": csv_A_path.name, "sha256": sha_A},
        "csv_partB": {"file": csv_B_path.name, "sha256": sha_B},
        "partB_falsification_register": {
            "flat_B5_minus_U4_failed_s": flat_B_fails,
            "band_l3u4_minus_U4_failed_s": band34_B_fails,
            "band_l5u4_minus_U4_failed_s": band54_B_fails,
            "band_l5u4_minus_U2_failed_s": band52_B_fails,
        },
        "partA_results": ordered_A,
        "partB_results": ordered_B,
    }
    manifest_out = out_root / "step3_banded_bisection_manifest.json"
    manifest_out.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    md: List[str] = [
        "# Step 3 Verification Report — Banded Primorial Bisection (`60k -> 14.84T`) & `GUARD-44` CRT Residual Audit",
        "",
        f"- **Band Cap:** `lambda_j <= {lam_num}/{lam_den}` (exact `fractions.Fraction`, zero floats, zero prime oracle above `isqrt(E)`)",
        f"- **Part A Scope:** `{len(ordered_A)}` full-interval cached midpoints (`E = {ordered_A[0]['E']:,}` .. `{ordered_A[-1]['E']:,}`)",
        f"- **Part B Scope:** `{len(ordered_B)}` worst-case odd-coprime `E_R4` primorial anchors (`s = 6..{max_s}`, up to `E = {ordered_B[-1]['E']:,}`)",
        f"- **Workers / Runtime:** `{workers}` (`<= 6` cap) | `{elapsed_ms} ms`",
        "",
        "## 1. Part B — High-Scale Primorial Bisection Survival (`E_s = 2*W_s + 4`, Exact `W_7` Block)",
        "",
        "| `s` | `p_s` | `E_s = 2*W_s + 4` | `z` | `#tail` | `bands` | `lam` | `T_z` | `CL+CU` | Exact `0-CC` | **Flat `B5-U4`** | **Band `(l3,u4)-U4`** | **Band `(l5,u4)-U4`** | **Band `(l5,u4)-U2`** | `Band U4/L54` | `PP_z` |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in ordered_B:
        md.append(
            f"| `{r['s']}` | `{r['p_s']}` | `{r['E']:,}` | `{r['z_cubic']:,}` | `{r['tail_prime_count']:,}` | "
            f"`{r['n_bands']}` | `{r['lam_total_str']}` | `{r['T_z']:,}` | `{r['CL_plus_CU']:,}` | "
            f"`{r['exact_zero_cc_floor']:+,}` | **`{r['margin_flat_54']:+,}`** | `{r['margin_band_34']:+,}` | "
            f"**`{r['margin_band_54']:+,}`** | `{r['margin_band_52']:+,}` | `{r['ratio_band_U4_over_L54']}` | `{r['PP_z']:,}` |"
        )

    md.extend([
        "",
        "## 2. Part C — `GUARD-44` Diagnostic: Quotient-Locked Banded Residual vs. Naive 1D CRT Triangle-Inequality Remainder",
        "",
        "| `s` | `E_s` | Non-QR Power-Free `%` | Block `T_z` | Ideal Main | Actual `|T_z - Ideal|` | Naive CRT `Flat-5` Rem | Naive CRT `Band-2` Rem | Naive `Band-2` `D_max` | `Band-2 Rem < Full T_z`? |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|",
    ])
    for r in ordered_B:
        md.append(
            f"| `{r['s']}` | `{r['E']:,}` | `{r['power_free_nonQR_pct']}%` | `{r['T_z']:,}` | "
            f"`{r['ideal_block_Tz_str']}` | **`{r['actual_quotient_residual_str']}`** | "
            f"`{r['naive_crt_rem_flat5_str']}` | `{r['naive_crt_rem_band2_str']}` | "
            f"`{r['naive_crt_dmax_band2_str']}` | `{'YES' if r['naive_crt_band2_lt_full_Tz'] else 'NO'}` |"
        )

    md.extend([
        "",
        "## 3. Part A — Full-Interval Upgrade Across All 24 Cached Step 1/2 Midpoints (`60k .. 2.09M`)",
        "",
        "| M | E | Lane | `bands` | `T_z` | Exact `0-CC` | Flat `B5-U4` | **Band `(l5,u4)-U4`** | Band Slack | `Band+CC30` | `Band U4/L54` | `PP_z` |",
        "|---:|---:|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for r in ordered_A:
        md.append(
            f"| {r['M']:,} | {r['E']:,} | {r['lane']} | {r['n_bands']} | {r['T_z']:,} | "
            f"{r['exact_zero_cc_floor']:+,} | {r['margin_flat_54_noCC']:+,} | "
            f"**{r['margin_band_54_noCC']:+,}** | {r['banded_slack_vs_exact_noCC']} | "
            f"{r['margin_band_54_withCC']:+,} | {r['ratio_U_band4_over_L_band54']} | {r['PP_z']:,} |"
        )

    report_path = out_root / "step3_verification_report.md"
    report_path.write_text("\n".join(md) + "\n", encoding="utf-8")
    logger.info(
        "Step 3 complete in %d ms -> %s, %s, %s, %s",
        elapsed_ms, manifest_out.name, csv_A_path.name, csv_B_path.name, report_path.name,
    )
    return manifest


def parse_args() -> argparse.Namespace:
    default_root = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(
        description="Step 3 Primorial Bisection Banded Convergence & GUARD-44 Audit"
    )
    parser.add_argument(
        "--manifest", type=Path, default=default_root / "step1_master_manifest.json",
        help="Path to Step 1 step1_master_manifest.json",
    )
    parser.add_argument(
        "--out-dir", type=Path, default=default_root,
        help="Output directory for Step 3 ledgers, CSVs, checkpoints, and report",
    )
    parser.add_argument(
        "--workers", type=int, default=6,
        help="Parallel worker processes, strictly capped at 6 (default: 6)",
    )
    parser.add_argument(
        "--max-s", type=int, default=12,
        help="Maximum primorial anchor index s to probe (6..12; default: 12 -> E = 14.84T)",
    )
    parser.add_argument(
        "--block-odds", type=int, default=255255,
        help="Odd chord count per high-scale primorial block (default: 255255 = W_7 / 2)",
    )
    parser.add_argument(
        "--lam-num", type=int, default=1,
        help="Numerator of rational band mass cap lam_cap (default: 1)",
    )
    parser.add_argument(
        "--lam-den", type=int, default=2,
        help="Denominator of rational band mass cap lam_cap (default: 2 -> lam_cap = 1/2)",
    )
    parser.add_argument(
        "--cc-k-limit", type=int, default=30,
        help="Number of smallest primes > z for Part A TrackBC curved-cell credit (default: 30)",
    )
    parser.add_argument(
        "--force", action="store_true",
        help="Ignore cached Step 3 checkpoint and recompute all targets",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    if not args.manifest.is_file():
        raise FileNotFoundError(f"Step 1 manifest not found: {args.manifest}")
    if not (6 <= args.max_s <= 12):
        raise ValueError("--max-s must be between 6 and 12.")
    run_step3(
        manifest_path=args.manifest.resolve(),
        out_root=args.out_dir.resolve(),
        workers=args.workers,
        max_s=args.max_s,
        block_odds=args.block_odds,
        lam_num=args.lam_num,
        lam_den=args.lam_den,
        cc_k_limit=args.cc_k_limit,
        force_recompute=args.force,
    )


if __name__ == "__main__":
    main()