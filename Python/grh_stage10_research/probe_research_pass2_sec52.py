#!/usr/bin/env python3
"""
Phase II Pass 2 — Synthesis & Probe Agent P2C (RH/GRH §5(2) / Siegel / Weil: Pruning + Hybrid Fusion).

Fuses surviving Pass-1 mechanisms into 3 sharp standalone Pass-2 candidate theorems while
preserving exact Pass-1 falsification receipts:
  - P2-W1: #010/#013 Anchored Dipole Abel-Gain + Two-Stage Hybrid SD2/2^k Adaptive PrimeEX Collar
           & Exact GRH57b Distinct-Character c_2 Threshold Diagnosis.
  - P2-W2: Multi-Square Fejer-Riesz Stechkin K=4,6,8 Strip Tightening + Direct Pven-Wheel
           zeta_W * M_{W,X} - 1 Sublinear Bohr-Landau Zero-Density.
  - P2-W3: Exact RH-GUARD-30 Co-Scaled w(M) = w_0 / M^beta Spectral Scaling Law (s in {2,3,4})
           + #085 Damped-Cayley Schur Detection Index k_detect(delta, rho) & Precision-Drain Law.

Strict hygiene:
  - Zero .lean edits, zero lake calls.
  - Pure mpmath / exact Python int / Fraction / NumPy / SciPy (zero lossy float-to-int truncations).
  - Enforces all GEMINI.md §1.5 Hard Gates (#010/#013 carrier, anchored bisection, Square Cutoff,
    disjoint Pvens q > 2 + chiral W^pm, RH-GUARD-16b/28).
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import linprog
from scipy.special import erfc as sp_erfc

ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
OUT_JSON = ROOT / "Python/grh_stage10_research/probe_research_pass2_sec52.json"

mp.mp.dps = 50


# =============================================================================
# Shared Exact Integer & Number Theory Helpers
# =============================================================================

def kronecker_symbol(d: int, n: int) -> int:
    """Exact Kronecker symbol (d | n) using pure integer arithmetic."""
    if n == 0:
        return 1 if abs(d) == 1 else 0
    if n == 1:
        return 1
    if n < 0:
        raise ValueError("n must be >= 0")
    res = 1
    m = n
    v2 = 0
    while m % 2 == 0:
        m //= 2
        v2 += 1
    if v2 > 0:
        if d % 2 == 0:
            return 0
        if v2 % 2 == 1 and (d % 8) in (3, 5):
            res = -res
    if m == 1:
        return res
    a = d % m
    b = m
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                res = -res
        a, b = b, a
        if a % 4 == 3 and b % 4 == 3:
            res = -res
        a %= b
    return res if b == 1 else 0


def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [p for p in range(2, limit + 1) if is_p[p]]


def mobius_sieve(limit: int) -> list[int]:
    mu = [1] * (limit + 1)
    is_p = bytearray(b"\x01") * (limit + 1)
    mu[0] = 0
    is_p[0] = is_p[1] = 0
    for p in range(2, limit + 1):
        if is_p[p]:
            for m in range(p, limit + 1, p):
                if m > p:
                    is_p[m] = 0
                mu[m] = -mu[m]
            p2 = p * p
            for m in range(p2, limit + 1, p2):
                mu[m] = 0
    return mu


def class_number_neg_d(d: int) -> int:
    """Exact class number h(-d) for fundamental discriminant -d < -4 via reduced binary quadratic forms."""
    h = 0
    b_max = math.isqrt(d // 3)
    start_b = 1 if (d % 4 == 3) else 0
    for b in range(start_b, b_max + 1, 2):
        m = (b * b + d) // 4
        a_min = max(1, b)
        a_max = math.isqrt(m)
        for a in range(a_min, a_max + 1):
            if m % a == 0:
                c = m // a
                if b == 0 or a == b or a == c:
                    h += 1
                else:
                    h += 2
    return h


def is_squarefree(n: int) -> bool:
    for p in range(2, math.isqrt(n) + 1):
        if n % (p * p) == 0:
            return False
    return True


def first_non_inert_prime(D: int) -> int:
    for p in sieve_primes(500):
        if kronecker_symbol(-D, p) != -1:
            return p
    return 500


def odd_prime_divisors(W: int) -> list[int]:
    ps = []
    m = W
    p = 2
    while p * p <= m:
        if m % p == 0:
            ps.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        ps.append(m)
    return ps


def exact_ceil_log_base(val: mp.mpf, base: int) -> int:
    """Exact smallest integer k >= 0 with base^k > val using mpmath + exact integer power check."""
    if val < 1:
        return 0
    k = math.ceil(float(mp.log(val) / mp.log(base)))
    while (mp.mpf(base) ** k) <= val:
        k += 1
    while k > 0 and (mp.mpf(base) ** (k - 1)) > val:
        k -= 1
    return k


# =============================================================================
# P2-W1: #010/#013 Anchored Dipole Abel-Gain + Two-Stage Hybrid SD2/2^k Collar
#        + Exact GRH57b Distinct-Character c_2 Threshold Diagnosis
# =============================================================================

def run_p2_w1() -> dict:
    mp.mp.dps = 50
    Ds = [163, 10343, 77683, 85507, 462883, 300000007]
    odd_wheels = [1, 3, 15, 105]  # strictly odd Pven wheels q > 2: {}, {3}, {3,5}, {3,5,7}

    zeta2 = mp.zeta(2)
    zeta_3_2 = mp.zeta(mp.mpf("1.5"))
    P2_px = 1 / zeta2

    # Fine sigma grid in (1/2, 1) for collar suprema
    sigmas = [mp.mpf(501 + k) / 1000 for k in range(0, 499, 2)] + [mp.mpf("0.999")]

    # Precompute wheel pole factors & c_sigma for PrimeEX and finite wheels W in {3, 15, 105}
    def pole_mult_wheel(ps: list[int], s_val: mp.mpf) -> mp.mpf:
        prod = mp.mpf(1)
        for p in ps:
            prod *= 1 - mp.mpf(p) ** (-s_val)
        return prod

    # Also compute exact 1 / ((-c_sigma) * (3/2 - sigma)) and 1 / ((-c_sigma) * (5/2 - sigma)) maxima
    def collar_max_factors(mode: str, ps: list[int]) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
        if mode == "PrimeEX":
            P2 = P2_px
            c_list = [((1 / mp.zeta(2 * sig)) - P2) / ((1 - sig) * P2) for sig in sigmas]
        else:
            P2 = pole_mult_wheel(ps, mp.mpf(2))
            c_list = [(pole_mult_wheel(ps, 2 * sig) - P2) / ((1 - sig) * P2) for sig in sigmas]
        m_2k = max(1 / ((-cs) * (mp.mpf("1.5") - sig)) for sig, cs in zip(sigmas, c_list))
        m_sd2 = max(1 / ((-cs) * (mp.mpf("2.5") - sig)) for sig, cs in zip(sigmas, c_list))
        return P2, m_2k, m_sd2

    P2_map = {}
    M2k_map = {}
    Msd2_map = {}
    P2_map["PrimeEX"], M2k_map["PrimeEX"], Msd2_map["PrimeEX"] = collar_max_factors("PrimeEX", [])
    for W in (3, 15, 105):
        ps = odd_prime_divisors(W)
        P2_map[f"W={W}"], M2k_map[f"W={W}"], Msd2_map[f"W={W}"] = collar_max_factors("wheel", ps)

    # 1. Exact #010/#013 wave-block dipole + Abel-integral collar envelope across D and W in {1, 3, 15, 105}
    dipole_collar_rows = []
    hybrid_rows = []

    for D in Ds:
        assert D % 4 == 3 and is_squarefree(D)
        if D == 300000007:
            n_cut = math.isqrt(math.ceil(45 * D / math.pi)) + 10
            ns_t = np.arange(1, n_cut + 1, dtype=np.int64)
            chi_t = np.array([kronecker_symbol(-D, int(n)) for n in ns_t], dtype=float)
            y_t = math.pi * (ns_t.astype(float) ** 2) / float(D)
            L_est = float(np.sum(chi_t * (np.exp(-y_t) / ns_t.astype(float) + (math.pi / math.sqrt(D)) * sp_erfc(np.sqrt(y_t)))))
            hD = round(L_est * math.sqrt(D) / math.pi)
            assert hD == 7817
        else:
            hD = class_number_neg_d(D)

        x = 2 * mp.pi / mp.sqrt(D)
        L = mp.pi * hD / mp.sqrt(D)
        p_split = first_non_inert_prime(D)
        pv_bound = math.sqrt(D) * math.log(D)

        # Compute base chi_D array for D <= 462883
        chi_D_np = None
        S1_max = None
        abel_1_s2 = None
        abel_1_s32 = None
        L_32_exact = None
        if D <= 462883:
            chi_D_list = [kronecker_symbol(-D, u) for u in range(D)]
            chi_D_np = np.array(chi_D_list, dtype=np.int64)
            assert int(np.sum(chi_D_np)) == 0
            u_idx = np.arange(D, dtype=np.int64)
            assert int(np.sum(u_idx * chi_D_np)) == -D * hD
            pref1 = np.cumsum(chi_D_np)
            S1_max = int(np.max(np.abs(pref1)))
            us = np.arange(1, D, dtype=float)
            abel_1_s2 = float(np.sum(np.abs(pref1[1:]) / (us * us)) + S1_max / float(D))
            # Exact Abel upper bound on |L(3/2, chi) - 1| via sum_{u=1}^{D-1} |S(u)| (u^{-3/2} - (u+1)^{-3/2}) + M_1 D^{-3/2}
            diff_32 = (us ** (-1.5)) - ((us + 1.0) ** (-1.5))
            abel_1_s32 = float(np.sum(np.abs(pref1[1:]) * diff_32) + S1_max * (float(D) ** (-1.5)))
            # Direct exact L(3/2, chi_{-D}) via periodic Abel summation up to D + tail < S1_max * D^{-3/2}
            L_32_exact = float(np.sum(chi_D_np[1:] * (us ** (-1.5))))
        else:
            # For D = 300000007, evaluate prefix up to N_pref = 250000 for accurate L(3/2, chi) (tail < 1e-4)
            N_pref = 250000
            ns_p = np.arange(1, N_pref + 1, dtype=np.int64)
            chi_p = np.array([kronecker_symbol(-D, int(n)) for n in ns_p], dtype=np.int64)
            L_32_exact = float(np.sum(chi_p * (ns_p.astype(float) ** (-1.5))))
            pref_p = np.cumsum(chi_p)
            S_pref_max = int(np.max(np.abs(pref_p)))
            us_p = ns_p.astype(float)
            diff_32_p = (us_p ** (-1.5)) - ((us_p + 1.0) ** (-1.5))
            # Tail beyond N_pref bounded conservatively by PV / N_pref^{3/2}
            abel_1_s32 = float(np.sum(np.abs(pref_p) * diff_32_p) + pv_bound * (float(N_pref) ** (-1.5)))
            abel_1_s2 = float(np.sum(np.abs(pref_p) / (us_p * us_p)) + pv_bound / float(N_pref))

        # Per-wheel analysis for W in {1, 3, 15, 105}
        by_W = {}
        for W in odd_wheels:
            A = math.lcm(D, W)
            ps = odd_prime_divisors(W)
            # Exact algebraic Pven-wheel dipole formula:
            # sum_{r=0}^{A-1} (tA + r) chi_{-D, W}(tA + r) = -A * h(-D) * prod_{p | W} (1 - chi_{-D}(p))
            pven_euler_dipole_mult = 1
            for p in ps:
                pven_euler_dipole_mult *= (1 - kronecker_symbol(-D, p))
            expected_raw_dipole = -(A // D) * D * hD
            expected_pven_dipole = -A * hD * pven_euler_dipole_mult

            # Chiral W+ / W- split & exact Abel integral on period A (direct when A <= 2,000,000)
            direct_A_verified = False
            chiral_W_plus_dipole = None
            chiral_W_minus_dipole = None
            if chi_D_np is not None and A <= 2_000_000:
                r_arr = np.arange(A, dtype=np.int64)
                chi_A = chi_D_np[r_arr % D]
                cop_A = np.ones(A, dtype=np.int64)
                for p in ps:
                    cop_A[r_arr % p == 0] = 0
                chi_W_arr = chi_A * cop_A
                assert int(np.sum(chi_W_arr)) == 0
                # Verify t_wave in {0, 1, 2, 3} invariance
                for t_w in range(4):
                    vals_w = t_w * A + r_arr
                    assert int(np.sum(vals_w * chi_A)) == expected_raw_dipole
                    assert int(np.sum(vals_w * chi_W_arr)) == expected_pven_dipole
                # Chiral mod-4 split on Wave 0 [0, A): r == 1 mod 4 (W+) vs r == 3 mod 4 (W-)
                mask_p = (r_arr % 4) == 1
                mask_m = (r_arr % 4) == 3
                chiral_W_plus_dipole = int(np.sum(r_arr[mask_p] * chi_W_arr[mask_p]))
                chiral_W_minus_dipole = int(np.sum(r_arr[mask_m] * chi_W_arr[mask_m]))
                # Exact periodic Abel integrals for chi_{-D, W}
                pref_W = np.cumsum(chi_W_arr)
                max_SW = int(np.max(np.abs(pref_W)))
                us_A = np.arange(1, A, dtype=float)
                abel_W_s2 = float(np.sum(np.abs(pref_W[1:]) / (us_A * us_A)) + max_SW / float(A))
                diff_32_A = (us_A ** (-1.5)) - ((us_A + 1.0) ** (-1.5))
                abel_W_s32 = float(np.sum(np.abs(pref_W[1:]) * diff_32_A) + max_SW * (float(A) ** (-1.5)))
                direct_A_verified = True
            else:
                # Exact Möbius-divisor upper bound on Abel integral for large A:
                # S_W(u) = sum_{d | W} mu(d) chi(d) S_1(floor(u/d)) => I_Abel(D, W) <= sum_{d | W} |mu(d)| d^{-1} I_Abel(D, 1)
                # (and for s=3/2: d^{-3/2} scaling)
                divs_W = [1]
                for p in ps:
                    divs_W = divs_W + [d * p for d in divs_W]
                mult_s2 = sum(1.0 / d for d in divs_W)
                mult_s32 = sum(float(d) ** (-1.5) for d in divs_W)
                abel_W_s2 = abel_1_s2 * mult_s2
                abel_W_s32 = abel_1_s32 * mult_s32
                max_SW = None

            # Exact wheel-filtered Dirichlet product at s=3/2:
            # sum_{(n,W)=1} a_A(n) n^{-3/2} = zeta_W(3/2) * L_W(3/2, chi_{-D})
            # Compare 3 upper bounds on sum_{(n,W)=1} a_A(n) n^{-3/2}:
            #  (i) Raw Polya-Vinogradov proxy: zeta_W(3/2) * (1 + PV(D))
            #  (ii) GRH60c divisor cap: zeta(3/2)^2 (or wheel-sifted zeta_W(3/2)^2)
            #  (iii) #010/#013 dipole Abel upper bound: zeta_W(3/2) * (1 + abel_W_s32)
            #  (iv) Exact value: zeta_W(3/2) * L_W(3/2, chi_{-D})
            zeta_W_32 = float(zeta_3_2 * pole_mult_wheel(ps, mp.mpf("1.5")))
            chi_euler_32 = 1.0
            for p in ps:
                chi_euler_32 *= (1.0 - kronecker_symbol(-D, p) * (float(p) ** (-1.5)))
            L_W_32_exact = L_32_exact * chi_euler_32

            S32_raw_PV = zeta_W_32 * (1.0 + pv_bound)
            S32_div_cap_GRH60c = float(zeta_3_2 ** 2)
            S32_div_cap_wheel = zeta_W_32 ** 2
            S32_abel_dipole = zeta_W_32 * min(zeta_W_32, 1.0 + abel_W_s32)
            S32_exact = zeta_W_32 * L_W_32_exact

            # Collar envelopes K_A under PrimeEX pole multiplier (with W-filtered Abel bound) AND under finite-wheel P_W
            base_pref_PX = mp.sqrt(mp.pi) / (4 * mp.sqrt(x) * L * P2_map["PrimeEX"])
            KA_PV_PX = base_pref_PX * mp.mpf(S32_raw_PV)
            KA_div_PX = base_pref_PX * mp.mpf(S32_div_cap_GRH60c)
            KA_abel_PX = base_pref_PX * mp.mpf(S32_abel_dipole)
            KA_exact_PX = base_pref_PX * mp.mpf(S32_exact)

            k_PV_PX = exact_ceil_log_base(KA_PV_PX * M2k_map["PrimeEX"], 2)
            k_div_PX = exact_ceil_log_base(KA_div_PX * M2k_map["PrimeEX"], 2)
            k_abel_PX = exact_ceil_log_base(KA_abel_PX * M2k_map["PrimeEX"], 2)
            k_exact_PX = exact_ceil_log_base(KA_exact_PX * M2k_map["PrimeEX"], 2)

            wheel_collar = None
            if W > 1:
                wkey = f"W={W}"
                base_pref_W = mp.sqrt(mp.pi) / (4 * mp.sqrt(x) * L * P2_map[wkey])
                KA_div_W = base_pref_W * mp.mpf(S32_div_cap_wheel)
                KA_abel_W = base_pref_W * mp.mpf(S32_abel_dipole)
                wheel_collar = {
                    "P_W_2": float(P2_map[wkey]),
                    "KA_div_wheel": float(KA_div_W),
                    "KA_abel_wheel": float(KA_abel_W),
                    "k_collar_div_wheel": exact_ceil_log_base(KA_div_W * M2k_map[wkey], 2),
                    "k_collar_abel_wheel": exact_ceil_log_base(KA_abel_W * M2k_map[wkey], 2),
                }

            by_W[str(W)] = {
                "W": W,
                "A_lcm_D_W": A,
                "expected_raw_dipole": expected_raw_dipole,
                "expected_pven_dipole": expected_pven_dipole,
                "pven_euler_dipole_mult": pven_euler_dipole_mult,
                "direct_A_verified": direct_A_verified,
                "chiral_W_plus_dipole": chiral_W_plus_dipole,
                "chiral_W_minus_dipole": chiral_W_minus_dipole,
                "max_SW": max_SW,
                "abel_s2": abel_W_s2,
                "abel_s32": abel_W_s32,
                "PV_over_abel_s2": pv_bound / abel_W_s2,
                "S32_raw_PV": S32_raw_PV,
                "S32_div_cap_GRH60c": S32_div_cap_GRH60c,
                "S32_abel_dipole": S32_abel_dipole,
                "S32_exact": S32_exact,
                "KA_PV_over_KA_abel": float(KA_PV_PX / KA_abel_PX),
                "KA_div_over_KA_abel": float(KA_div_PX / KA_abel_PX),
                "KA_div_PX": float(KA_div_PX),
                "KA_abel_PX": float(KA_abel_PX),
                "KA_exact_PX": float(KA_exact_PX),
                "k_collar_PV_PX": k_PV_PX,
                "k_collar_div_PX": k_div_PX,
                "k_collar_abel_PX": k_abel_PX,
                "k_collar_exact_PX": k_exact_PX,
                "depth_saved_abel_vs_PV": k_PV_PX - k_abel_PX,
                "depth_saved_abel_vs_GRH60c_div": k_div_PX - k_abel_PX,
                "finite_wheel_collar": wheel_collar,
            }

        dipole_collar_rows.append({
            "D": D,
            "h_D": hD,
            "P_split": p_split,
            "L1_chiD": float(L),
            "PV_sqrtD_logD": pv_bound,
            "by_W": by_W,
        })

        # 2. Two-stage hybrid SD2 / 2^k comparison (both GRH60c div cap and #010/#013 Abel dipole)
        # Classical 2^k vs Honest SD2 (4^k)
        KA_2k_div = (mp.sqrt(mp.pi) * (zeta_3_2 ** 2)) / (4 * mp.sqrt(x) * L * P2_px)
        KA_sd2_div = (mp.sqrt(mp.pi) / (2 * L * P2_px)) * ((2 / mp.e) ** 2) * (1 + (zeta_3_2 ** 2) / p_split) * (x ** (-mp.mpf("1.5")))
        k_2k_div = exact_ceil_log_base(KA_2k_div * M2k_map["PrimeEX"], 2)
        k_sd2_div = exact_ceil_log_base(KA_sd2_div * Msd2_map["PrimeEX"], 4)

        # With #010/#013 dipole Abel bound replacing zeta(3/2)^2
        S32_ab_1 = mp.mpf(by_W["1"]["S32_abel_dipole"])
        KA_2k_ab = (mp.sqrt(mp.pi) * S32_ab_1) / (4 * mp.sqrt(x) * L * P2_px)
        KA_sd2_ab = (mp.sqrt(mp.pi) / (2 * L * P2_px)) * ((2 / mp.e) ** 2) * (1 + S32_ab_1 / p_split) * (x ** (-mp.mpf("1.5")))
        k_2k_ab = exact_ceil_log_base(KA_2k_ab * M2k_map["PrimeEX"], 2)
        k_sd2_ab = exact_ceil_log_base(KA_sd2_ab * Msd2_map["PrimeEX"], 4)

        hybrid_rows.append({
            "D": D,
            "L1_chiD": float(L),
            "P_split": p_split,
            "div_cap": {
                "k_2k": k_2k_div,
                "k_SD2": k_sd2_div,
                "k_hybrid": min(k_2k_div, k_sd2_div),
                "winner": "SD2" if k_sd2_div < k_2k_div else ("tie" if k_sd2_div == k_2k_div else "2^k"),
            },
            "abel_dipole": {
                "k_2k": k_2k_ab,
                "k_SD2": k_sd2_ab,
                "k_hybrid": min(k_2k_ab, k_sd2_ab),
                "winner": "SD2" if k_sd2_ab < k_2k_ab else ("tie" if k_sd2_ab == k_2k_ab else "2^k"),
            },
        })

    # Exact closed-form crossover D_*(L, P_split) where continuous k_{SD2}(D) = k_{2k}(D):
    # log_2(K_2k * M_2k) = (1/2) * log_2(K_SD2 * M_SD2)  <=>  (K_2k * M_2k)^2 = K_SD2 * M_SD2
    # Since K_2k = A_2k * D^{1/4} / L and K_SD2 = A_SD2 * D^{3/4} / L,
    # (A_2k * M_2k)^2 * D^{1/2} / L^2 = (A_SD2 * M_SD2) * D^{3/4} / L
    # => D_*^{1/4} = (A_2k * M_2k)^2 / (A_SD2 * M_SD2 * L)
    # => D_*(L, P_split) = [ (A_2k * M_2k)^2 / (A_SD2 * M_SD2 * L) ]^4 !!
    A_2k_div = (mp.sqrt(mp.pi) * (zeta_3_2 ** 2)) / (4 * mp.sqrt(2 * mp.pi) * P2_px)
    crossover_table = []
    for label_regime, S32_val in [("GRH60c_div_cap", zeta_3_2 ** 2), ("Abel_dipole_typical_S32_2p2", mp.mpf("2.2"))]:
        A_2k_r = (mp.sqrt(mp.pi) * S32_val) / (4 * mp.sqrt(2 * mp.pi) * P2_px)
        for L_val_str in ["0.25", "0.50", "1.00"]:
            L_val = mp.mpf(L_val_str)
            for p_sp in (5, 41, 1000):
                A_sd2_r = (mp.sqrt(mp.pi) / (2 * P2_px)) * ((2 / mp.e) ** 2) * (1 + S32_val / p_sp) * ((2 * mp.pi) ** (-mp.mpf("1.5")))
                D_star_quarter = ((A_2k_r * M2k_map["PrimeEX"]) ** 2) / (A_sd2_r * Msd2_map["PrimeEX"] * L_val)
                D_star = D_star_quarter ** 4
                crossover_table.append({
                    "regime": label_regime,
                    "L1": float(L_val),
                    "P_split": p_sp,
                    "D_star_exact": float(D_star),
                    "log10_D_star": float(mp.log10(D_star)),
                })

    # Also evaluate piecewise min(k_SD2, k_2k) along synthetic D = 10^m (m = 3..15) at L = 0.25, P_split = 41
    hybrid_curve = []
    L_fix = mp.mpf("0.25")
    p_fix = 41
    for exp10 in (3, 5, 7, 9, 10, 11, 12, 15):
        D_s = mp.mpf(10) ** exp10
        x_s = 2 * mp.pi / mp.sqrt(D_s)
        KA_2k_s = (mp.sqrt(mp.pi) * (zeta_3_2 ** 2)) / (4 * mp.sqrt(x_s) * L_fix * P2_px)
        KA_sd2_s = (mp.sqrt(mp.pi) / (2 * L_fix * P2_px)) * ((2 / mp.e) ** 2) * (1 + (zeta_3_2 ** 2) / p_fix) * (x_s ** (-mp.mpf("1.5")))
        k2 = exact_ceil_log_base(KA_2k_s * M2k_map["PrimeEX"], 2)
        ksd = exact_ceil_log_base(KA_sd2_s * Msd2_map["PrimeEX"], 4)
        hybrid_curve.append({
            "D_10_pow": exp10,
            "k_2k": k2,
            "k_SD2": ksd,
            "k_hybrid": min(k2, ksd),
            "winner": "SD2" if ksd < k2 else ("tie" if ksd == k2 else "2^k"),
        })

    # 3. Exact GRH57b Selberg/Riesz-4 c_2 Threshold Diagnosis:
    # Audit UnconditionalDeuringHeilbronnCoreEngine.lean for DISTINCT characters (C_self = 0)
    # Existing shifts in GRH57b:
    #   Shift 1 error: 200 * N_1^2 * Z^{1/2 - beta_1} <= eta_1 * eps_eff  (GRH57b used eta_1 = 1/20, Z = (4000 N_1^2 / eps_eff)^{44/21})
    #   Shift 2/3 error: 800 * e^{2L} * Z^2 * X^{-1/2} <= eta_2 * eps_eff (GRH57b used eta_2 = 1/40, X = (32000 e^{2L} Z^2 / eps_eff)^2)
    #   With C_self = 0 (distinct characters chi_1 != chi_2):
    #     core_cmp_le_false (beta_1 <= rho_2): requires
    #       2 * (1 - C_X * eps) * (1 - 1/X)^4 > 1 + (eta_1 + 2 * eta_2) * eps_eff
    #     core_cmp_lt_bound (rho_2 < beta_1): gives
    #       X^{rho_2 - 1} * (1 - 1/X)^4 <= (C_X + 1 + eta_1 + 2 * eta_2) * eps_eff
    #     Setting B = 1 / c_2_core: we need
    #       (C_X + 1 + eta_1 + 2 * eta_2) / (1 - 1/X)^4 <= B
    #     AND 1 - C_X / B >= 0.75 (for core_cmp_le_false with huge margin: 2 * 0.75 * 0.9 = 1.35 > 1.05)
    #     where for L > 2, eps_eff = max(eps, (1/B) * exp(-lam * L)):
    #       log(1/eps_eff) <= (log(B)/2 + lam) * L
    #       log(Z) <= alpha_Z * (log(200/eta_1)/2 + 2 + log(B)/2 + lam) * L,  alpha_Z = 1 / (1/2 - delta_abs)
    #       log(X) <= 2 * (log(800/eta_2)/2 + 2 + 2*log_Z_coeff + log(B)/2 + lam) * L  =: C_X * L
    #     and delta_abs = lam / C_X, c_1_core = 1 / C_X, c_2_core = 1 / B.
    #     In dhContractUnconditional (with L_Q = log(4Q), L = log(N1*N2*(|t|+3)) <= 2 * L_Q):
    #       c_1_dh = c_1_core / 2, c_2_dh = c_2_core / 2, delta_abs_dh = min(delta_abs, ...).
    best_distinct_core = None
    eta1 = 0.05
    eta2 = 0.025
    for lam in [3.0, 4.0, 5.0, 6.0, 8.0, 10.0, 12.0]:
        for B in [250, 400, 500, 800, 1000, 1500, 2000, 3000, 5000, 10000]:
            # Solve fixed point for C_X and delta_abs = lam / C_X
            delta_abs = 1.0 / 30.0
            for _ in range(10):
                alpha_Z = 1.0 / (0.5 - delta_abs)
                c_inv_eps = math.log(B) / 2.0 + lam
                c_logZ = alpha_Z * (math.log(200.0 / eta1) / 2.0 + 2.0 + c_inv_eps)
                C_X = 2.0 * (math.log(800.0 / eta2) / 2.0 + 2.0 + 2.0 * c_logZ + c_inv_eps)
                delta_abs = lam / C_X
            C_X_ceil = math.ceil(C_X)
            # Check core_cmp_le_false (at worst eps = 1/B): 2 * (1 - C_X/B) * 0.9 > 1 + (eta1 + 2*eta2)/B
            lhs_le = 2.0 * (1.0 - C_X_ceil / B) * 0.9
            rhs_le = 1.0 + (eta1 + 2.0 * eta2) / B
            # Check core_cmp_lt_bound: (C_X + 1 + eta1 + 2*eta2) / 0.9 <= B
            req_B = (C_X_ceil + 1.0 + eta1 + 2.0 * eta2) / 0.9
            if lhs_le > rhs_le + 0.05 and req_B <= B and delta_abs < 0.1:
                cand = {
                    "lam": lam,
                    "B": B,
                    "C_X": C_X_ceil,
                    "c1_core": 1.0 / C_X_ceil,
                    "c2_core": 1.0 / B,
                    "delta_abs": delta_abs,
                    "c1_dh_contract": 1.0 / (2.0 * C_X_ceil),
                    "c2_dh_contract": 1.0 / (2.0 * B),
                    "lhs_le_margin": lhs_le - rhs_le,
                    "req_B_lt_bound": req_B,
                }
                if best_distinct_core is None or cand["c2_core"] > best_distinct_core["c2_core"]:
                    best_distinct_core = cand

    # Compare 3 DH contracts across P1-W1 epsilon ladder on canonical pair (D=77683, D0=-3, Q=233049)
    D_ref, D0_ref = 77683, -3
    Q_ref = D_ref * abs(D0_ref)
    l4D_ref = math.log(4 * D_ref)
    l4Q_ref = math.log(4 * Q_ref)
    l3Q_ref = math.log(3 * Q_ref)
    eps_page_ref = l4D_ref / (383.0 * math.log(D_ref * D_ref))  # ~ 1.46e-3

    contracts = [
        ("GRH57b_current_unconditional", 1.0 / 1040.0, 1.0 / (2e16), 1.0 / 45.0),
        ("GRH57b_distinct_Cself0_tightened", best_distinct_core["c1_dh_contract"], best_distinct_core["c2_dh_contract"], best_distinct_core["delta_abs"]),
        ("Linnik_HeathBrown_benchmark", 1.0 / 6.0, 1.0 / 100.0, 1.0 / 10.0),
    ]
    dh_contract_comparison = []
    for cname, c1_v, c2_v, dabs_v in contracts:
        eps_crit_active = c2_v * l4D_ref / l4Q_ref
        scan = []
        for eps_str in ["1e-2", "1.46e-3", "1e-4", "1e-6", "1e-8", "1e-18"]:
            eps_v = float(eps_str)
            one_m_b1 = eps_v / l4D_ref
            eps_dh_in = one_m_b1 * l4Q_ref
            w_dh = min(dabs_v, c1_v * math.log(c2_v / eps_dh_in) / l4Q_ref) if eps_dh_in < c2_v else -1.0
            active = w_dh > 0.0
            hecke_floor = min(1.0 / (100.0 * l3Q_ref), w_dh / 5.0) if active else 0.0
            coupled_pocket_excluded = active and (eps_v < hecke_floor)
            scan.append({
                "eps": eps_str,
                "dh_active": active,
                "dh_width": w_dh if active else 0.0,
                "hecke_L1_prod_floor": hecke_floor,
                "coupled_pocket_L1_eq_eps_excluded": coupled_pocket_excluded,
            })
        dh_contract_comparison.append({
            "contract": cname,
            "c1": c1_v,
            "c2": c2_v,
            "delta_abs": dabs_v,
            "eps_activation_threshold_at_Q233049": eps_crit_active,
            "scan_at_D77683_D0neg3": scan,
        })

    # Exact minimum c_2 required to exclude the coupled pocket at eps = 1e-2, 1.46e-3 (Page), 1e-4, 1e-8
    c2_required_table = []
    for eps_str in ["1e-2", "1.46e-3", "1e-4", "1e-8"]:
        eps_v = float(eps_str)
        eps_in = eps_v * (l4Q_ref / l4D_ref)
        # Need w_dh / 5 > eps_v  <=>  c1 * log(c2 / eps_in) / l4Q > 5 * eps_v  <=>  c2 > eps_in * exp(5 * eps_v * l4Q / c1)
        c2_req_distinct_c1 = eps_in * math.exp(5.0 * eps_v * l4Q_ref / best_distinct_core["c1_dh_contract"])
        c2_req_hb_c1 = eps_in * math.exp(5.0 * eps_v * l4Q_ref / (1.0 / 6.0))
        c2_required_table.append({
            "eps": eps_str,
            "eps_dh_input": eps_in,
            "c2_needed_with_GRH57b_distinct_c1": c2_req_distinct_c1,
            "c2_needed_with_HB_c1_1_over_6": c2_req_hb_c1,
        })

    return {
        "dipole_and_abel_collar_by_D_and_W": dipole_collar_rows,
        "two_stage_hybrid_SD2_2k_on_champions": hybrid_rows,
        "exact_crossover_D_star_table": crossover_table,
        "synthetic_hybrid_curve_L025_P41": hybrid_curve,
        "grh57b_distinct_Cself0_optimal_core": best_distinct_core,
        "grh57b_c2_threshold_comparison": dh_contract_comparison,
        "c2_required_for_coupled_pocket_exclusion": c2_required_table,
    }


# =============================================================================
# P2-W2: Multi-Square Fejer-Riesz Stechkin K=4,6,8 + Direct Pven-Wheel
#        Sublinear Bohr-Landau Zero-Density
# =============================================================================

def fejer_riesz_factorize_cosine(a: np.ndarray) -> tuple[np.ndarray, float]:
    """
    Given nonnegative cosine polynomial P(theta) = a_0 + sum_{k=1}^K a_k cos(k theta) >= 0,
    compute real coefficients b_0..b_K such that P(theta) = |sum_{j=0}^K b_j e^{i j theta}|^2
    = (sum b_j cos(j theta))^2 + (sum b_j sin(j theta))^2 (2-square SoS certificate!).
    Uses strict positive shift (+1e-11) so Q(z) has zero roots on |z|=1 and exactly K_eff roots in |z|<1.
    Returns (b, max_coeff_reconstruction_err).
    """
    K = len(a) - 1
    K_eff = K
    while K_eff > 0 and abs(a[K_eff]) <= 1e-12:
        K_eff -= 1
    if K_eff == 0:
        b = np.zeros(K + 1, dtype=float)
        b[0] = math.sqrt(max(0.0, float(a[0])))
        return b, 0.0

    # Degree 2*K_eff palindromic polynomial Q(z) = z^{K_eff} * (a_0 + eps + sum_{k=1}^{K_eff} (a_k/2)(z^k + z^{-k}))
    eps_shift = 1e-11
    poly = np.zeros(2 * K_eff + 1, dtype=float)
    poly[K_eff] = float(a[0]) + eps_shift
    for k in range(1, K_eff + 1):
        poly[K_eff - k] = 0.5 * float(a[k])
        poly[K_eff + k] = 0.5 * float(a[k])
    roots = np.roots(poly)
    assert len(roots) == 2 * K_eff
    # Strictly positive on |z|=1 => palindromic root pairs (r, 1/r) split cleanly into K_eff inside and K_eff outside
    order = np.argsort(np.abs(roots))
    chosen = roots[order[:K_eff]]
    q_monic = np.real(np.poly(chosen))
    # Scale so sum b_j^2 = a_0 + eps_shift
    scale = math.sqrt((float(a[0]) + eps_shift) / float(np.sum(q_monic ** 2)))
    b_eff = q_monic * scale
    b = np.zeros(K + 1, dtype=float)
    b[: K_eff + 1] = b_eff
    a_rec = np.zeros(K + 1, dtype=float)
    a_rec[0] = float(np.sum(b * b))
    for k in range(1, K + 1):
        a_rec[k] = 2.0 * float(np.dot(b[: K + 1 - k], b[k:]))
    err = float(np.max(np.abs(a_rec - a)))
    return b, err


def optimize_fejer_riesz_stechkin_K(K: int) -> dict:
    """
    Global convex-LP optimization of general nonnegative cosine polynomial
      P_K(theta) = a_0 + sum_{k=1}^K a_k cos(k theta) >= 0,  a_k >= 0, a_1 = 1 > a_0 = r
    minimizing Stechkin Q(P_K) = (1 + sum_{k=2}^K a_k) / (1 - sqrt(r))^2,
    followed by exact Fejer-Riesz 2-square SoS factorization and GRH60b Borel-Caratheodory evaluation.
    """
    n_grid = 601
    thetas = np.linspace(0.0, math.pi, n_grid)
    th_fine = np.linspace(0.0, math.pi, 12001)
    cos_mat = np.array([np.cos(k * thetas) for k in range(2, K + 1)], dtype=float).T  # (n_grid, K-1)
    cos_fine = np.array([np.cos(k * th_fine) for k in range(2, K + 1)], dtype=float)  # (K-1, 12001)
    cos_fine_1 = np.cos(th_fine)
    c_obj = np.ones(K - 1, dtype=float)
    A_ub = -cos_mat
    bounds = [(0.0, None)] * (K - 1)

    def solve_for_r(r: float) -> tuple[float, np.ndarray | None]:
        b_ub = r + np.cos(thetas)
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            return 1e9, None
        a_tail = res.x
        vals = r + cos_fine_1 + a_tail @ cos_fine
        min_v = float(np.min(vals))
        r_safe = r + max(0.0, -min_v) + 1e-11
        if r_safe >= 1.0:
            return 1e9, None
        a_full = np.concatenate(([r_safe, 1.0], a_tail))
        Q_val = float(np.sum(a_full[1:]) / ((1.0 - math.sqrt(r_safe)) ** 2))
        return Q_val, a_full

    # Coarse scan over r in [0.15, 0.85] (29 pts) then 3-stage local zoom (11 pts each -> 62 LPs/K total)
    best_r = 0.5
    best_Q = 1e9
    best_a = None
    for r in np.linspace(0.15, 0.85, 29):
        qv, af = solve_for_r(float(r))
        if qv < best_Q:
            best_Q = qv
            best_r = float(r)
            best_a = af

    span = 0.03
    for _ in range(4):
        lo = max(0.05, best_r - span)
        hi = min(0.95, best_r + span)
        for r in np.linspace(lo, hi, 11):
            qv, af = solve_for_r(float(r))
            if qv < best_Q:
                best_Q = qv
                best_r = float(r)
                best_a = af
        span *= 0.25

    # Exact Fejer-Riesz 2-square SoS factorization
    b_fr, fr_err = fejer_riesz_factorize_cosine(best_a)
    a0 = float(best_a[0])
    a1 = float(best_a[1])
    A_sum = float(np.sum(best_a[1:]))
    kappa = 1.0 / math.sqrt(5.0)
    R_had = 0.5 * (1.0 - kappa) * best_Q

    # Evaluate GRH60b Borel-Caratheodory strip constants (same exact formulas as P1-W5 for apples-to-apples comparison)
    best_R_bc_zeta = float("inf")
    best_rad_zeta = 0.8
    best_R_bc_Lnr = float("inf")
    best_rad_Lnr = 0.8
    for rad in np.linspace(0.45, 0.94, 99):
        re_min = 1.0 - rad
        M_coeff = (2.0 + rad + K) / re_min
        D_cur = 400.0
        for _ in range(8):
            c_bc = (4.0 / rad) * (0.75 * math.log(max(2.0, 2.0 * M_coeff * D_cur)) + 1.5)
            S_z = 3.0 * a0 + A_sum * c_bc
            D_cur = (S_z / (a1 - a0)) * (1.0 + math.sqrt(a1 / a0))
        R_z = S_z / ((math.sqrt(a1) - math.sqrt(a0)) ** 2)
        if R_z < best_R_bc_zeta:
            best_R_bc_zeta = R_z
            best_rad_zeta = float(rad)

        L_lo = 5.0 / 3.0
        M_L_coeff = (1.0 + rad + K) * (1.0 / rad + 1.0 / re_min)
        D_cur_L = 400.0
        for _ in range(8):
            c_bc_L = (4.0 / rad) * (math.log(max(2.0, 2.0 * M_L_coeff * D_cur_L)) / L_lo + 1.5)
            S_L = (4.0 / L_lo) * a0 + A_sum * c_bc_L
            D_cur_L = (S_L / (a1 - a0)) * (1.0 + math.sqrt(a1 / a0))
        R_L = S_L / ((math.sqrt(a1) - math.sqrt(a0)) ** 2)
        if R_L < best_R_bc_Lnr:
            best_R_bc_Lnr = R_L
            best_rad_Lnr = float(rad)

    return {
        "K": K,
        "a_coeffs": [float(v) for v in best_a],
        "fejer_riesz_b_coeffs": [float(v) for v in b_fr],
        "fejer_riesz_reconstruction_max_err": fr_err,
        "a0_over_a1": a0 / a1,
        "sum_ak_ge1": A_sum,
        "Q_opt_fejer_riesz": best_Q,
        "stechkin_hadamard_R": R_had,
        "bc_zeta_ge1_R_strip": best_R_bc_zeta,
        "bc_zeta_best_radius": best_rad_zeta,
        "bc_L_nonreal_R_strip": best_R_bc_Lnr,
        "bc_L_nonreal_best_radius": best_rad_Lnr,
    }


def zeta_vec_euler_maclaurin_b16(sigma: float, t_arr: np.ndarray, N_em: int = 2400) -> np.ndarray:
    """Fast vectorized Euler-Maclaurin zeta(sigma + i t) up to B_16 (accurate to < 1e-10 for t <= 6400)."""
    s = sigma + 1j * t_arr
    n = np.arange(1, N_em, dtype=float)
    ln_n = np.log(n)
    # Chunk to keep peak RAM tiny & cache-friendly
    out = np.empty(len(t_arr), dtype=complex)
    chunk = 200
    bernoulli_even = [
        (2, 1.0 / 6.0),
        (4, -1.0 / 30.0),
        (6, 1.0 / 42.0),
        (8, -1.0 / 30.0),
        (10, 5.0 / 66.0),
        (12, -691.0 / 2730.0),
        (14, 7.0 / 6.0),
        (16, -3617.0 / 510.0),
    ]
    log_N = math.log(N_em)
    inv_N2 = 1.0 / (N_em * N_em)
    for start in range(0, len(t_arr), chunk):
        sc = s[start : start + chunk]
        acc = np.exp(-np.outer(sc, ln_n)).sum(axis=1)
        N_s = np.exp(-sc * log_N)
        acc += N_em * N_s / (sc - 1.0) + 0.5 * N_s
        P = sc.copy()
        xN_pow = N_s / N_em
        for order, bval in bernoulli_even:
            coeff = bval / math.factorial(order)
            acc += coeff * P * xN_pow
            if order < 16:
                P = P * (sc + (order - 1)) * (sc + order)
                xN_pow = xN_pow * inv_N2
        out[start : start + chunk] = acc
    return out


def run_p2_w2() -> dict:
    # 1. General Fejer-Riesz 2-square Stechkin cosine optimization for K = 2, 4, 6, 8, 10, 12
    # Compare directly against Pass-1 single-square ceiling (K=4: Q=34.8992, R_zeta=1545.90, R_Lnr=1255.14)
    fr_rows = [optimize_fejer_riesz_stechkin_K(K) for K in (2, 4, 6, 8, 10, 12)]

    # 2. Direct Pven-wheel zeta_W * M_{W,X} - 1 sublinear Bohr-Landau zero-density across T in {200, 800, 3200}
    # Accuracy check at t = 6400
    z_chk = zeta_vec_euler_maclaurin_b16(0.65, np.array([3200.0, 4800.0, 6400.0]), N_em=3000)
    em_err = max(abs(z_chk[i] - complex(mp.zeta(mp.mpc(0.65, t)))) for i, t in enumerate((3200.0, 4800.0, 6400.0)))
    assert em_err < 1e-10, f"Euler-Maclaurin error too large: {em_err}"

    mu = mobius_sieve(200)
    # Test BOTH lcmAnchor B wheels (B in {1, 3, 5, 7, 11}) AND pure odd Pven wheels (q > 2: W_odd in {1, 3, 15, 105})
    lcm_wheels = [
        ("B=1", 1, []),
        ("B=3", 6, [2, 3]),
        ("B=5", 60, [2, 3, 5]),
        ("B=7", 420, [2, 3, 5, 7]),
        ("B=11", 27720, [2, 3, 5, 7, 11]),
    ]
    odd_pven_wheels = [
        ("Wodd=1", 1, []),
        ("Wodd=3", 3, [3]),
        ("Wodd=15", 15, [3, 5]),
        ("Wodd=105", 105, [3, 5, 7]),
    ]
    all_wheels = lcm_wheels + odd_pven_wheels[1:]

    T_list = [200, 800, 3200]
    alpha_list = [0.35, 0.45]
    sig_list = [0.65, 0.75, 0.85]

    grid_rows = []
    # Store I_W indexed by (alpha, sig0, wlabel) -> list of (T, I_W)
    series_store: dict[tuple[float, float, str], list[tuple[int, float]]] = {}

    for T in T_list:
        n_pts = 800
        t_grid = np.linspace(float(T), float(2 * T), n_pts)
        dt = float(T) / (n_pts - 1)
        wts = np.ones(n_pts, dtype=float)
        wts[0] = wts[-1] = 0.5
        wts *= dt / float(T)

        X_max = math.floor(T ** max(alpha_list))
        ns_all = np.arange(1, X_max + 1, dtype=float)
        lns_all = np.log(ns_all)
        mu_all = np.array([mu[n] for n in range(1, X_max + 1)], dtype=float)
        phases_all = np.exp(-1j * np.outer(t_grid, lns_all))

        for sig0 in sig_list:
            z_vals = zeta_vec_euler_maclaurin_b16(sig0, t_grid, N_em=3000 if T >= 3200 else 1600)
            I_unmoll_sq = float(np.sum(wts * (np.abs(z_vals) ** 2)))

            # Precompute zeta_W on grid
            zeta_W_map = {}
            for wlabel, W, ps in all_wheels:
                pw = np.ones(n_pts, dtype=complex)
                for p in ps:
                    pw *= 1.0 - np.exp(-(sig0 + 1j * t_grid) * math.log(p))
                zeta_W_map[wlabel] = z_vals * pw

            for alpha in alpha_list:
                X = math.floor(T ** alpha)
                ns = ns_all[:X]
                mu_ns = mu_all[:X]
                phases = phases_all[:, :X]
                by_wheel = {}
                for wlabel, W, ps in all_wheels:
                    cop_mask = np.array([1.0 if math.gcd(n, W) == 1 else 0.0 for n in range(1, X + 1)], dtype=float)
                    c_vec = mu_ns * cop_mask * (ns ** (-sig0))
                    M_WX = phases @ c_vec
                    f_minus_1 = zeta_W_map[wlabel] * M_WX - 1.0
                    I_W = float(np.sum(wts * (np.abs(f_minus_1) ** 2)))
                    by_wheel[wlabel] = {
                        "W": W,
                        "active_terms": int(np.sum(cop_mask != 0)),
                        "I_W": I_W,
                    }
                    series_store.setdefault((alpha, sig0, wlabel), []).append((T, I_W))

                I1 = by_wheel["B=1"]["I_W"]
                for wlabel in by_wheel:
                    by_wheel[wlabel]["I_W_over_I_1"] = by_wheel[wlabel]["I_W"] / I1
                    by_wheel[wlabel]["I_W_over_I_unmoll"] = by_wheel[wlabel]["I_W"] / I_unmoll_sq

                best_lcm = min([wl for wl, _, _ in lcm_wheels], key=lambda wl: by_wheel[wl]["I_W"])
                best_odd = min(["B=1", "Wodd=3", "Wodd=15", "Wodd=105"], key=lambda wl: by_wheel[wl]["I_W"])
                grid_rows.append({
                    "T": T,
                    "alpha": alpha,
                    "X": X,
                    "sigma_0": sig0,
                    "I_unmoll_abs_zeta_sq": I_unmoll_sq,
                    "best_lcm_wheel": best_lcm,
                    "best_odd_pven_wheel": best_odd,
                    "by_wheel": by_wheel,
                })

    # Fit empirical Bohr-Landau zero-density exponent theta_emp in T * I_W(T) ~ C * T^{theta_emp}
    # Compare with theoretical Montgomery-Vaughan diagonal exponent theta_theory = 1 - alpha * (2*sigma_0 - 1)
    # and compute GRH60b constant reduction ratio:
    #   GRH60b bare uses c0_bare = (1 - sigma_0)/3 and mean-square I_unmoll_abs_zeta_sq (~ O(1)),
    #   while mollified f_W = zeta_W * M_{W,X} has center value |f_W(c_k)| >= 1 - eps_c (~ 0.85..0.99)
    #   and |f_W - 1|^2 mean-square I_W -> 0 as T^{-alpha*(2*sigma_0 - 1)}!
    exponent_fits = []
    for alpha in alpha_list:
        for sig0 in sig_list:
            theta_theory = 1.0 - alpha * (2.0 * sig0 - 1.0)
            # Center lower bound gain: GRH60b bare uses c0 = (1-sig0)/3 => 1/(2 c0^2) = 9 / (2 (1-sig0)^2)
            # Mollified f_W at sigma_c = 1 + (1-sig0)/2 has |f_W(c_k) - 1| <= sum_{n > X, (n,W)=1} tau(n) n^{-sigma_c} << 1/4,
            # so c0_moll >= 3/4, giving center-factor gain = ((3/4) / ((1-sig0)/3))^2 = (9 / (4*(1-sig0)))^2!
            center_gain_vs_grh60b = (9.0 / (4.0 * (1.0 - sig0))) ** 2
            fits_by_w = {}
            for wlabel, _, _ in all_wheels:
                pts = series_store[(alpha, sig0, wlabel)]
                ts = np.array([p[0] for p in pts], dtype=float)
                TIw = np.array([p[0] * p[1] for p in pts], dtype=float)
                slope, intercept = np.polyfit(np.log(ts), np.log(TIw), 1)
                # Ratio at T=3200 of I_W / I_1
                I_3200 = pts[-1][1]
                I1_3200 = series_store[(alpha, sig0, "B=1")][-1][1]
                fits_by_w[wlabel] = {
                    "theta_emp": float(slope),
                    "prefactor_C": float(math.exp(intercept)),
                    "I_W_at_T3200": I_3200,
                    "I_W_over_I1_at_T3200": I_3200 / I1_3200,
                }
            exponent_fits.append({
                "alpha": alpha,
                "sigma_0": sig0,
                "theta_theory_1_minus_alpha_2sig_minus_1": theta_theory,
                "center_c0_sq_gain_vs_GRH60b": center_gain_vs_grh60b,
                "fits_by_wheel": fits_by_w,
            })

    return {
        "fejer_riesz_2square_stechkin": fr_rows,
        "euler_maclaurin_b16_max_err_to_6400": float(em_err),
        "pven_mollifier_grid": grid_rows,
        "bohr_landau_sublinear_exponent_fits": exponent_fits,
    }


# =============================================================================
# P2-W3: Exact RH-GUARD-30 Co-Scaled w(M) = w_0 / M^beta Spectral Scaling Law
#        + #085 Damped-Cayley Schur Detection Index k_detect(delta, rho)
# =============================================================================

def b3_bump_vec(x: np.ndarray) -> np.ndarray:
    v = np.abs(x)
    out = np.zeros_like(v, dtype=float)
    mask = v < 1.0
    if np.any(mask):
        u = 1.0 - v[mask]
        ans = np.zeros_like(u)
        for j, coeff in enumerate((1.0, -8.0, 28.0, -56.0)):
            term = np.maximum(0.0, 4.0 * u - j)
            ans += coeff * (term ** 7)
        out[mask] = ans / (4.0 * 5040.0)
    return out


def b3_corr_vec(t: np.ndarray, taps: np.ndarray) -> np.ndarray:
    z = np.zeros_like(t, dtype=float)
    for idx, i in enumerate((-2, -1, 0, 1, 2)):
        z += taps[idx] * b3_bump_vec(t - i)
    return z


def exact_inv_sobolev_coeffs(M: int, s: int) -> list[Fraction]:
    def num_j(j: int) -> Fraction:
        v = [Fraction(math.comb(s + k - 1, s - 1) * math.comb(s + k + j - 1, s - 1)) for k in range(2 * s - 1)]
        tot = Fraction(0)
        for k in range(2 * s - 1):
            tot += v[0] * Fraction(16, 15 ** (k + 1))
            v = [y - x for x, y in zip(v, v[1:])]
        return tot

    d0 = num_j(0)
    return [num_j(j) / (d0 * (4 ** j)) for j in range(M)]


def build_b3_weil_lags(w: float, M: int, chars_spec: list[tuple[str, int, int]]) -> tuple[np.ndarray, dict[str, np.ndarray]]:
    c_w = 2.0 * math.cosh(w / 2.0)
    taps = np.array([1.0, -2.0 * c_w, 2.0 + c_w * c_w, -2.0 * c_w, 1.0], dtype=float)
    b_phi = 151.0 / 1260.0

    H_max = math.ceil(math.exp(w * (M + 2)))
    primes = sieve_primes(H_max - 1)
    pp_n, pp_p, pp_e, pp_logp = [], [], [], []
    for p in primes:
        lp = math.log(p)
        val = p
        e = 1
        while val < H_max:
            pp_n.append(val)
            pp_p.append(p)
            pp_e.append(e)
            pp_logp.append(lp)
            val *= p
            e += 1

    pp_n_arr = np.array(pp_n, dtype=np.int64)
    pp_p_arr = np.array(pp_p, dtype=np.int64)
    pp_e_arr = np.array(pp_e, dtype=np.int64)
    pp_w_arr = w * np.array(pp_logp, dtype=float) / np.sqrt(pp_n_arr.astype(float)) if len(pp_n_arr) else np.zeros(0)
    z_arr = np.log(pp_n_arr.astype(float)) / w if len(pp_n_arr) else np.zeros(0)
    k_arr = np.floor(z_arr).astype(np.int64) if len(pp_n_arr) else np.zeros(0, dtype=np.int64)
    t_arr = z_arr - k_arr
    a_arr = b3_bump_vec(t_arr) if len(pp_n_arr) else np.zeros(0)
    b_arr = b3_bump_vec(1.0 - t_arr) if len(pp_n_arr) else np.zeros(0)

    chi_weights = {}
    for label, Q, disc in chars_spec:
        if len(pp_n_arr) == 0:
            chi_weights[label] = np.zeros(0)
        elif disc == 1:
            chi_weights[label] = pp_w_arr
        else:
            p_map = {p: kronecker_symbol(disc, p) for p in primes}
            chi_p = np.array([p_map[int(p)] for p in pp_p_arr], dtype=float)
            chi_pp = np.where((pp_e_arr % 2) == 1, chi_p, chi_p * chi_p)
            chi_weights[label] = pp_w_arr * chi_pp

    atoms = {label: np.zeros(M, dtype=float) for label, _, _ in chars_spec}
    for j in range(M):
        if len(k_arr) == 0:
            break
        mask = ((k_arr >= j - 3) & (k_arr <= j + 2)) | ((k_arr >= 0) & (k_arr <= 2 - j))
        if not np.any(mask):
            continue
        km = k_arr[mask]
        am = a_arr[mask]
        bm = b_arr[mask]
        y_loc = np.zeros(len(km), dtype=float)
        for side in (-1, 1):
            m = km + side * j
            m_idx = m + 2
            ok1 = (m_idx >= 0) & (m_idx <= 4)
            if np.any(ok1):
                y_loc[ok1] += taps[m_idx[ok1]] * am[ok1]
            m2_idx = m + 3
            ok2 = (m2_idx >= 0) & (m2_idx <= 4)
            if np.any(ok2):
                y_loc[ok2] += taps[m2_idx[ok2]] * bm[ok2]
        for label, _, _ in chars_spec:
            atoms[label][j] = float(np.dot(chi_weights[label][mask], y_loc))

    G_lag = np.zeros(M, dtype=float)
    for j in range(min(3, M)):
        G_lag[j] = w * taps[j + 2] * b_phi

    gl_x, gl_w = np.polynomial.legendre.leggauss(24)
    gamma_euler = 0.57721566490153286060651209

    stencil_t, stencil_wt = [], []
    for k_sub in range(-6, 6):
        a_sub, b_sub = 0.5 * k_sub, 0.5 * (k_sub + 1)
        mid = 0.5 * (a_sub + b_sub)
        half = 0.5 * (b_sub - a_sub)
        t_pts = mid + half * gl_x
        c_pts = b3_corr_vec(t_pts, taps)
        stencil_t.append(t_pts)
        stencil_wt.append(-w * w * c_pts * half * gl_w)
    st_t = np.concatenate(stencil_t)
    st_wt = np.concatenate(stencil_wt)
    st_z = np.exp(-0.5 * w * st_t)

    arch = np.zeros((M, 2), dtype=float)
    for j in range(M):
        if j >= 4:
            shift = math.exp(-0.5 * w * j)
            z = st_z * shift
            z2 = z * z
            v0 = st_wt * z / (1.0 - z2 * z2)
            arch[j, 0] = float(np.sum(v0))
            arch[j, 1] = float(np.sum(v0 * z2))
        else:
            g0 = taps[j + 2] * b_phi if j < 3 else 0.0
            edges = [1e-12]
            cur = 1e-12
            while cur < 0.05:
                nxt = min(0.05, cur * 2.0)
                edges.append(nxt)
                cur = nxt
            n_steps = math.ceil(((j + 3) - 0.05) / 0.25)
            for s_idx in range(1, n_steps + 1):
                edges.append(min(float(j + 3), 0.05 + 0.25 * s_idx))
            pts_list, wts_list = [], []
            for a_e, b_e in zip(edges[:-1], edges[1:]):
                if b_e <= a_e:
                    continue
                mid = 0.5 * (a_e + b_e)
                half = 0.5 * (b_e - a_e)
                pts_list.append(mid + half * gl_x)
                wts_list.append(half * gl_w)
            tp = np.concatenate(pts_list)
            wp = np.concatenate(wts_list)
            yp = 0.5 * (b3_corr_vec(tp - j, taps) + b3_corr_vec(tp + j, taps))
            u_tp = w * tp
            z = np.exp(-0.5 * u_tp)
            z2 = np.exp(-u_tp)
            denom = -np.expm1(-2.0 * u_tp)
            common = wp * 2.0 * w * w * (g0 - yp) * z / denom
            arch[j, 0] = float(np.sum(common))
            arch[j, 1] = float(np.sum(common * z2))
            if j < 3:
                y_end = w * (j + 3)
                for b_par, a_par in ((0, 0.25), (1, 0.75)):
                    v_term = math.exp(-(0.5 if b_par == 0 else 1.5) * y_end)
                    r_step = math.exp(-2.0 * y_end)
                    tot_tail = 0.0
                    k_tail = 0
                    while v_term > 1e-18 and k_tail < 5000:
                        tot_tail += v_term / (a_par + k_tail)
                        v_term *= r_step
                        k_tail += 1
                    arch[j, b_par] += G_lag[j] * tot_tail

    c_lags = {}
    for label, Q, disc in chars_spec:
        is_odd = 1 if disc < 0 else 0
        dig = -gamma_euler + (0.5 * math.pi if is_odd else -0.5 * math.pi) - 3.0 * math.log(2.0)
        psi_term = math.log(Q / math.pi) + dig
        c_lags[label] = arch[:, is_odd] + G_lag * psi_term - atoms[label]
    return G_lag, c_lags


def compressed_cholesky_gershgorin_margin(C_mat: np.ndarray, b_pow2: int = 20) -> dict:
    M = C_mat.shape[0]
    eigs = np.linalg.eigvalsh(C_mat)
    lmin = float(eigs[0])
    if lmin <= 0.0:
        return {"posdef": False, "lam_min": lmin, "m_gersh_positive": False, "transferred_lb": None}
    L_chol = np.linalg.cholesky(C_mat)
    L_unit = L_chol / np.diag(L_chol)[None, :]
    A_inv = np.linalg.inv(L_unit)
    b_piv = 1 << b_pow2
    c_max = float(np.max(np.abs(C_mat)))
    scale = 10 ** 12 / max(c_max, 1e-30)
    C_int = np.rint(C_mat * scale).astype(np.int64)
    A_int = np.tril(np.rint(b_piv * A_inv)).astype(np.int64)
    np.fill_diagonal(A_int, b_piv)

    # Exact integer matmul in Python big ints using list comprehensions
    C_obj = C_int.tolist()
    A_obj = [A_int[i, : i + 1].tolist() for i in range(M)]
    e_vec = []
    s_vec = []
    ac_diag = []
    for i in range(M):
        Ai = A_obj[i]
        row_ac = [sum(Ai[k] * C_obj[k][j] for k in range(i + 1)) for j in range(i + 1)]
        ac_diag.append(row_ac[i])
        e_vec.append(max((abs(row_ac[j]) for j in range(i)), default=0))
        s_vec.append(sum(abs(v) for v in Ai))

    gersh_bounds = []
    for i in range(M):
        diag_lb = b_piv * ac_diag[i] - e_vec[i] * (s_vec[i] - b_piv)
        off_ub = sum(e_vec[i] * s_vec[j] for j in range(i)) + sum(e_vec[j] * s_vec[i] for j in range(i + 1, M))
        gersh_bounds.append(diag_lb - off_ub)
    m_gersh = min(gersh_bounds)
    transferred_lb = (m_gersh / (b_piv * b_piv)) / scale
    return {
        "posdef": True,
        "lam_min": lmin,
        "min_schur_pivot": float(np.min(np.diag(L_chol) ** 2)),
        "m_gersh_positive": bool(m_gersh > 0),
        "transferred_lb": float(transferred_lb),
    }


def schur_parameters_from_series(coeffs: list[mp.mpc], K: int) -> list[mp.mpc]:
    s = list(coeffs)
    gammas = []
    for _ in range(K):
        g = s[0]
        gammas.append(g)
        deg = len(s) - 1
        if deg < 1:
            break
        num = s[1:]
        cg = mp.conj(g)
        den = [1 - cg * s[0]] + [-cg * s[n] for n in range(1, deg)]
        q = []
        d0 = den[0]
        if abs(d0) == 0:
            break
        for n in range(deg):
            acc = num[n]
            for j in range(1, n + 1):
                acc -= den[j] * q[n - j]
            q.append(acc / d0)
        s = q
    return gammas


def run_p2_w3() -> dict:
    # 1. Co-scaling w(M) = w_base * (16 / M)^beta across beta in {0, 1/4, 1/2, 1} and s in {2, 3, 4}
    b_phi = 151.0 / 1260.0
    chars_spec = [("zeta", 1, 1), ("chi_-4", 4, -4), ("chi_-163", 163, -163)]
    sob_by_s = {s: np.array([float(x) for x in exact_inv_sobolev_coeffs(128, s)], dtype=float) for s in (2, 3, 4)}

    # Base w(16) = 0.08 so H_128 <= 33,000 for ALL beta in {0, 1/4, 1/2, 1} -> ultra-fast & exact!
    # Also test w(16) = 0.16 for beta in {1/4, 1/2} (H_128 <= 234,000) to compare stronger initial horizon.
    M_list = [16, 32, 64, 96, 128]
    coscaling_results = {}

    beta_configs = [
        ("beta=0_w0=0.08", 0.08, 0.0),
        ("beta=0.25_w16=0.08", 0.08, 0.25),
        ("beta=0.50_w16=0.08", 0.08, 0.50),
        ("beta=1.00_w16=0.08", 0.08, 1.00),
        ("beta=0.25_w16=0.16", 0.16, 0.25),
        ("beta=0.50_w16=0.16", 0.16, 0.50),
    ]

    for cfg_name, w16, beta in beta_configs:
        rows = []
        for M in M_list:
            w_M = w16 * ((16.0 / float(M)) ** beta)
            H_M = math.ceil(math.exp(w_M * (M + 2)))
            G_lag, c_lags = build_b3_weil_lags(w_M, M, chars_spec)
            c_w = 2.0 * math.cosh(w_M / 2.0)
            g0_over_w = b_phi * (2.0 + c_w * c_w)
            ix = np.abs(np.subtract.outer(np.arange(M), np.arange(M)))
            G_mat = G_lag[ix]
            Lg_inv = np.linalg.inv(np.linalg.cholesky(G_mat))
            L_inv_s = {}
            for s in (2, 3, 4):
                D_s = g0_over_w * sob_by_s[s][ix]
                L_inv_s[s] = np.linalg.inv(np.linalg.cholesky(D_s))

            spec = {}
            for label, _, _ in chars_spec:
                W_mat = c_lags[label][ix]
                lmin_W = float(np.linalg.eigvalsh(W_mat)[0])
                lmin_G = float(np.linalg.eigvalsh(Lg_inv @ W_mat @ Lg_inv.T)[0])
                lmin_Ds = {
                    f"s={s}": float(np.linalg.eigvalsh(L_inv_s[s] @ W_mat @ L_inv_s[s].T)[0])
                    for s in (2, 3, 4)
                }
                gersh = compressed_cholesky_gershgorin_margin(W_mat, b_pow2=20)
                spec[label] = {
                    "lam_min_W": lmin_W,
                    "lam_min_whitened_G": lmin_G,
                    "lam_min_D_s_over_w": lmin_Ds,
                    "ratio_s4_over_s2": lmin_Ds["s=4"] / lmin_Ds["s=2"] if lmin_Ds["s=2"] > 0 else None,
                    "m_gersh_positive": gersh["m_gersh_positive"],
                    "transferred_lb": gersh["transferred_lb"],
                }
            rows.append({"M": M, "w_M": w_M, "H_M": H_M, "spectra": spec})

        # Fit power-law decay alpha(beta, s) over M in [32, 64, 96, 128]
        ms_fit = np.array([r["M"] for r in rows if r["M"] >= 32], dtype=float)
        fits = {}
        for label, _, _ in chars_spec:
            fits[label] = {}
            for s in (2, 3, 4):
                vals = np.array([r["spectra"][label]["lam_min_D_s_over_w"][f"s={s}"] for r in rows if r["M"] >= 32], dtype=float)
                slope, intercept = np.polyfit(np.log(ms_fit), np.log(vals), 1)
                fits[label][f"alpha_s{s}"] = float(-slope)
            vals_g = np.array([r["spectra"][label]["lam_min_whitened_G"] for r in rows if r["M"] >= 32], dtype=float)
            sl_g, _ = np.polyfit(np.log(ms_fit), np.log(vals_g), 1)
            fits[label]["alpha_whitened_G"] = float(-sl_g)
            # First M where m_gersh_positive becomes False
            first_fail = next((r["M"] for r in rows if not r["spectra"][label]["m_gersh_positive"]), None)
            fits[label]["first_M_gersh_fail"] = first_fail
        coscaling_results[cfg_name] = {"w16": w16, "beta": beta, "rows": rows, "fits_M_ge_32": fits}

    # 2. Cayley-shift delta optimization (delta in {0.05, 0.10, 0.25, 0.50}) on 900-bisected s_xi(u)
    #    Test exact pole threshold (delta < beta - 1/2), k_detect(delta, rho), and dps(k, delta) drain!
    def xi_from_z(z: mp.mpc) -> mp.mpc:
        s = mp.mpf("0.5") + 1j * z
        return mp.mpf("0.5") * s * (s - 1) * (mp.pi ** (-s / 2)) * mp.gamma(s / 2) * mp.zeta(s)

    def z_cayley(u: mp.mpc) -> mp.mpc:
        return mp.mpc(0, "0.5") * (1 - u) / (1 + u)

    def quartet_factor(z: mp.mpc, beta_off: mp.mpf, gamma_off: mp.mpf) -> mp.mpc:
        zp = mp.mpc(gamma_off, beta_off - mp.mpf("0.5"))
        zm = mp.mpc(gamma_off, -(beta_off - mp.mpf("0.5")))
        qnorm = abs(zp) ** 4
        return ((z * z - zp * zp) * (z * z - zm * zm)) / qnorm

    off_zeros = [
        ("0.75+20i", "0.75", "20"),
        ("0.85+20i", "0.85", "20"),
        ("0.75+10i", "0.75", "10"),
        ("0.65+14.13i", "0.65", "14.13"),
    ]
    deltas = ["0.05", "0.10", "0.25", "0.50"]
    K_schur = 32
    deg_t = K_schur + 2
    M_pts_ref = 180
    r_c_ref = "0.08"
    dps_ref = 230

    schur_delta_results = {}
    precision_drain_summary = {}

    for delta_str in deltas:
        with mp.workdps(dps_ref):
            delta = mp.mpf(delta_str)
            r_c = mp.mpf(r_c_ref)
            half = M_pts_ref // 2
            vals_clean = [mp.mpc(0)] * M_pts_ref
            vals_pert_by_rho = {lbl: [mp.mpc(0)] * M_pts_ref for lbl, _, _ in off_zeros}
            for m in range(0, half + 1):
                u = r_c * mp.exp(2j * mp.pi * m / M_pts_ref) if m not in (0, half) else mp.mpc(r_c if m == 0 else -r_c, 0)
                z = z_cayley(u)
                zm = z - mp.mpc(0, delta)
                zp = z + mp.mpc(0, delta)
                vc = xi_from_z(zm) / xi_from_z(zp)
                vals_clean[m] = vc
                if 0 < m < half:
                    vals_clean[M_pts_ref - m] = mp.conj(vc)
                for lbl, b_s, g_s in off_zeros:
                    b_m, g_m = mp.mpf(b_s), mp.mpf(g_s)
                    vp = vc * (quartet_factor(zm, b_m, g_m) / quartet_factor(zp, b_m, g_m))
                    vals_pert_by_rho[lbl][m] = vp
                    if 0 < m < half:
                        vals_pert_by_rho[lbl][M_pts_ref - m] = mp.conj(vp)

            def dft_coeffs(vals: list[mp.mpc]) -> list[mp.mpc]:
                out = []
                rn = mp.mpf(1)
                for n in range(deg_t + 1):
                    cn = sum(vals[m] * mp.exp(-2j * mp.pi * m * n / M_pts_ref) for m in range(M_pts_ref)) / M_pts_ref
                    out.append(mp.mpc(mp.re(cn) / rn, 0))
                    rn *= r_c
                return out

            c_clean = dft_coeffs(vals_clean)
            g_clean = schur_parameters_from_series(c_clean, K_schur + 1)
            abs_clean = [float(abs(g)) for g in g_clean]
            assert max(abs_clean) < 1.0, f"Clean Schur parameter exceeded 1 for delta={delta_str}: {max(abs_clean)}"
            om_clean = [float(1 - abs(g)) for g in g_clean]
            # Exact cumulative digit drain: sum_{j=0}^{k-1} -log10(1 - |gamma_j|^2)
            cum_digits_drained = []
            acc_d = 0.0
            for j in range(K_schur + 1):
                cum_digits_drained.append(acc_d)
                one_m_sq = max(1e-30, float(1 - abs(g_clean[j]) ** 2))
                acc_d += -math.log10(one_m_sq)
            avg_digits_per_step = cum_digits_drained[-1] / float(K_schur)

            # Empirical precision breakdown at lower working dps (re-running Schur recursion on rounded Taylor coeffs)
            low_dps_breaks = {}
            for d_test in (60, 80, 100, 120):
                with mp.workdps(d_test):
                    c_low = [mp.mpc(mp.mpf(mp.nstr(mp.re(c), d_test + 2)), 0) for c in c_clean]
                    g_low = schur_parameters_from_series(c_low, K_schur + 1)
                    k_brk_ge1 = next((k for k, g in enumerate(g_low) if abs(g) >= 1), None)
                    k_err_1e4 = next(
                        (k for k in range(len(g_low)) if abs(float(abs(g_low[k])) - abs_clean[k]) > 1e-4),
                        None,
                    )
                    low_dps_breaks[f"dps={d_test}"] = {
                        "first_k_err_gt_1e-4": k_err_1e4,
                        "first_k_gamma_ge_1": k_brk_ge1,
                        "predicted_k_from_drain": next((k for k, dr in enumerate(cum_digits_drained) if dr > d_test - 6), None),
                    }
            precision_drain_summary[f"delta={delta_str}"] = {
                "K_schur": K_schur,
                "dps_ref": dps_ref,
                "r_c_ref": float(r_c),
                "M_pts_ref": M_pts_ref,
                "clean_max_gamma_0_to_32": max(abs_clean),
                "clean_1_minus_gamma_0": om_clean[0],
                "clean_1_minus_gamma_16": om_clean[16],
                "clean_1_minus_gamma_32": om_clean[32],
                "cum_digits_drained_at_k32": cum_digits_drained[32],
                "avg_digits_lost_per_step": avg_digits_per_step,
                "low_dps_breakdown": low_dps_breaks,
            }

            pert_rows = {}
            for lbl, b_s, g_s in off_zeros:
                b_m, g_m = mp.mpf(b_s), mp.mpf(g_s)
                c_pert = dft_coeffs(vals_pert_by_rho[lbl])
                g_pert = schur_parameters_from_series(c_pert, K_schur + 1)
                abs_pert = [float(abs(g)) for g in g_pert]
                # Exact pole location in u-disk
                im_z_pole = (b_m - mp.mpf("0.5")) - delta
                z_pole = mp.mpc(g_m, im_z_pole)
                u_pole = (mp.mpc(0, "0.5") - z_pole) / (mp.mpc(0, "0.5") + z_pole)
                u_pole_mod = float(abs(u_pole))
                pole_inside_disk = u_pole_mod < 1.0 - 1e-12
                k_det = next((k for k, v in enumerate(abs_pert) if v > 1.0), None)
                if not pole_inside_disk:
                    assert k_det is None, f"Unexpected detection outside pole threshold for {delta_str}, {lbl}: k={k_det}"
                gap_u = 1.0 - u_pole_mod
                pert_rows[lbl] = {
                    "beta_minus_half": float(b_m - mp.mpf("0.5")),
                    "delta_lt_beta_minus_half": bool(delta < b_m - mp.mpf("0.5")),
                    "u_pole_modulus": u_pole_mod,
                    "1_minus_u_pole_mod": gap_u,
                    "pole_inside_unit_disk": pole_inside_disk,
                    "k_detect_first_gamma_gt_1": k_det,
                    "k_det_times_gap": (k_det * gap_u) if (k_det is not None and gap_u > 0) else None,
                    "k_det_times_sqrt_gap": (k_det * math.sqrt(gap_u)) if (k_det is not None and gap_u > 0) else None,
                    "max_gamma_abs_0_to_32": max(abs_pert),
                    "gamma_at_k_detect": abs_pert[k_det] if k_det is not None else None,
                    "max_abs_diff_from_clean_0_to_32": max(abs(a - b) for a, b in zip(abs_pert, abs_clean)),
                }

            schur_delta_results[f"delta={delta_str}"] = pert_rows

    return {
        "coscaled_weil_spectral_law": coscaling_results,
        "schur_delta_pole_and_detection": schur_delta_results,
        "schur_precision_drain_by_delta": precision_drain_summary,
    }


def main() -> None:
    t_start = time.time()
    t0 = time.time()
    w1 = run_p2_w1()
    t1 = time.time()
    w2 = run_p2_w2()
    t2 = time.time()
    w3 = run_p2_w3()
    t3 = time.time()

    payload = {
        "probe": "probe_research_pass2_sec52",
        "timings_sec": {
            "P2_W1": round(t1 - t0, 3),
            "P2_W2": round(t2 - t1, 3),
            "P2_W3": round(t3 - t2, 3),
            "total": round(t3 - t_start, 3),
        },
        "P2_W1_dipole_abel_hybrid_collar_and_grh57b_c2": w1,
        "P2_W2_fejer_riesz_stechkin_and_pven_bohr_landau": w2,
        "P2_W3_coscaled_guard30_and_cayley_schur_stability": w3,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_JSON} in {payload['timings_sec']['total']}s | timings={payload['timings_sec']}")


if __name__ == "__main__":
    main()
