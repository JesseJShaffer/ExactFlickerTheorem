#!/usr/bin/env python3
"""
Phase II Pass 2 — Synthesis & Hybrid Fusion Probe (P2A: Native-EFT Discrete).
Tests P2-D1 (Legendre Gate G6 Hybrid), P2-D2 (Goldbach Growing-Aperture K-orial / 4*W_N Ratchet Hybrid),
and P2-D3 (Twin Primes p>=37 Portfolio Dichotomy + B<0 vs B>0 Carrier Classification).

STRICT RULES:
- ZERO int(float(...)) or int(gmpy2.mpfr(...)) on coordinates, bins, or indices.
- Exact Python int, fractions.Fraction, math.isqrt, math.floor, math.ceil only.
- Read-only on Batch 23 artifacts; zero Lean edits.
"""

from collections import Counter, defaultdict
from fractions import Fraction
import gzip
import json
import math
from pathlib import Path
import time
import numpy as np

ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
B23 = ROOT / "research" / "Codex_GapPlacement_Batch23"
OUT_JSON = ROOT / "Python" / "grh_stage10_research" / "probe_research_pass2_discrete.json"


# ---------------------------------------------------------------------------
# Exact integer utilities (NO int(float(...)) anywhere)
# ---------------------------------------------------------------------------

def sieve_primes(limit: int) -> np.ndarray:
    if limit < 2:
        return np.empty(0, dtype=np.int64)
    is_p = np.ones(limit + 1, dtype=np.bool_)
    is_p[:2] = False
    r = math.isqrt(limit)
    for p in range(2, r + 1):
        if is_p[p]:
            is_p[p * p :: p] = False
    return np.flatnonzero(is_p).astype(np.int64)


def iroot3(n: int) -> int:
    if n <= 0:
        return 0
    a, b = 0, 1 << ((n.bit_length() + 2) // 3)
    while b - a > 1:
        m = (a + b) // 2
        if m * m * m <= n:
            a = m
        else:
            b = m
    return a


def is_prime_64(n: int) -> bool:
    """Deterministic Miller-Rabin for all n < 3,317,044,064,679,887,385,961,981."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def frac_info(num: int, den: int) -> dict:
    if den == 0:
        return {"fraction": None, "float": None}
    f = Fraction(num, den)
    return {"fraction": f"{f.numerator}/{f.denominator}", "float": float(f)}


def buchstab_distinct_triprime_integral(alpha: float, n_pts: int = 2000) -> float:
    """
    Compute I(alpha) = int_{alpha}^{1/3} ln((1-2u)/u) / (u*(1-u)) du.
    For head cutoff y = x^alpha (with alpha in [1/4, 1/3)), asymptotic D / P -> I(alpha),
    2*D / P -> 2*I(alpha), and global (T - Q) / P -> 1 - 2*I(alpha).
    """
    if alpha >= 1.0 / 3.0:
        return 0.0
    us = np.linspace(alpha, 1.0 / 3.0, n_pts + 1)
    # Exclude endpoint u = 1/3 where integrand = 0 smoothly
    vals = np.zeros_like(us)
    mask = us < (1.0 / 3.0 - 1e-15)
    u = us[mask]
    vals[mask] = np.log((1.0 - 2.0 * u) / u) / (u * (1.0 - u))
    return float(np.trapezoid(vals, us))


# ---------------------------------------------------------------------------
# P2-D1: Legendre Gate G6 Hybrid
# ---------------------------------------------------------------------------

def analyze_legendre_shell_p2(S: int, primes_up_to_S: np.ndarray, hs=(2, 4, 8),
                              anchors=(12, 30, 60, 210), want_a30_dist=False,
                              want_type2=False):
    """Exact square-cutoff (q <= S) Legendre open shell (S^2, (S+1)^2) analyzer."""
    L = S * S + 1 + (S & 1)
    lane0 = (L % 4) // 2  # 0 => W+ (1 mod 4), 1 => W- (3 mod 4)
    lanes = (np.arange(S, dtype=np.uint8) + lane0) & 1

    z = math.isqrt(S)
    odd_p = primes_up_to_S[(primes_up_to_S > 2) & (primes_up_to_S <= S)]
    inv2 = (odd_p + 1) // 2
    first_idx = (((-L) % odd_p) * inv2) % odd_p

    c2 = np.zeros(S, dtype=np.uint8)
    c4 = np.zeros(S, dtype=np.uint8)
    c8 = np.zeros(S, dtype=np.uint8)
    head2 = np.zeros(S, dtype=np.bool_)

    h2, h4, h8 = 2 * z, 4 * z, 8 * z
    for p, idx0 in zip(odd_p.tolist(), first_idx.tolist()):
        if p <= h2:
            head2[idx0::p] = True
        elif p <= h4:
            c2[idx0::p] += 1
        elif p <= h8:
            c4[idx0::p] += 1
        else:
            c8[idx0::p] += 1

    out = {}
    for h in hs:
        hz = h * z
        if h == 2:
            hk = head2
            m_arr = c2 + c4 + c8
        elif h == 4:
            hk = head2 | (c2 > 0)
            m_arr = c4 + c8
        else:
            hk = head2 | (c2 > 0) | (c4 > 0)
            m_arr = c8
        hc = ~hk

        lane_res = {}
        for l_idx, l_name in ((0, "W+"), (1, "W-")):
            mask = hc & (lanes == l_idx)
            T = int(np.count_nonzero(mask))
            mv = m_arr[mask]
            Q = int(mv.sum(dtype=np.int64))
            P = int(np.count_nonzero(mv == 0))
            S_cnt = int(np.count_nonzero(mv == 1))
            M = int(np.count_nonzero(mv == 2))
            D = int(np.count_nonzero(mv == 3))
            assert T == P + S_cnt + M + D
            assert T - Q == P - M - 2 * D
            lane_res[l_name] = {
                "T": T, "Q": Q, "P": P, "S_semi_cube": S_cnt, "M": M, "D": D,
                "T_minus_Q": T - Q,
                "Q_over_T": float(Fraction(Q, T)) if T else None,
                "margin_TQ_over_T": float(Fraction(T - Q, T)) if T else None,
                "margin_TQ_over_P": float(Fraction(T - Q, P)) if P else None,
                "twoD_over_P": float(Fraction(2 * D, P)) if P else None,
            }

        # Type-II bilinear dispersion check: compare exact Q against naive Mertens/independence prediction
        type2_info = None
        if want_type2:
            # Exact total head-clear count T_tot = T_+ + T_-
            T_tot = lane_res["W+"]["T"] + lane_res["W-"]["T"]
            Q_tot = lane_res["W+"]["Q"] + lane_res["W-"]["Q"]
            # Naive local independence prediction: sum_{hz < p <= S} (T_tot / p)
            tail_ps = odd_p[odd_p > hz]
            harm_tail = float(np.sum(1.0 / tail_ps)) if len(tail_ps) else 0.0
            Q_naive_indep = T_tot * harm_tail
            # Exact cofactor-weighted source prediction: each p in (hz, S] hits exact #odd multiples in shell,
            # times empirical survival probability rho_hz = T_tot / S (ignoring p-cofactor correlation!)
            raw_hits_sum = 0
            for p, idx0 in zip(odd_p[odd_p > hz].tolist(), first_idx[odd_p > hz].tolist()):
                if idx0 < S:
                    raw_hits_sum += (S - 1 - idx0) // p + 1
            Q_raw_times_rho = raw_hits_sum * (T_tot / S)
            # True ratio Q_tot / Q_raw_times_rho measures Buchstab-cofactor enhancement (since u_cof < S^2/p has higher hz-roughness!)
            type2_info = {
                "T_tot": T_tot,
                "Q_tot": Q_tot,
                "T_minus_Q_tot": T_tot - Q_tot,
                "Q_over_T": float(Fraction(Q_tot, T_tot)) if T_tot else None,
                "required_relative_slack_1_minus_Q_over_T": float(Fraction(T_tot - Q_tot, T_tot)) if T_tot else None,
                "harmonic_tail_sum": harm_tail,
                "Q_naive_T_times_harm": Q_naive_indep,
                "raw_odd_hits_gt_hz": raw_hits_sum,
                "Q_raw_times_rho": Q_raw_times_rho,
                "buchstab_cofactor_boost_Q_over_Qrawrho": Q_tot / Q_raw_times_rho if Q_raw_times_rho > 0 else None,
                "discrepancy_Q_minus_Qnaive_over_T": (Q_tot - Q_naive_indep) / T_tot if T_tot else None,
            }

        # Cellwise Phi^cell / P at A in anchors
        cell_res = {}
        a30_dist = None
        if anchors:
            n_vals = L + 2 * np.arange(S, dtype=np.int64)
            for A in anchors:
                t_arr = n_vals // A
                t0 = int(t_arr[0])
                t_rel = t_arr - t0
                ntiles = int(t_rel[-1]) + 1
                tot_P = tot_phi = tot_loss = tot_D = tot_M = 0
                max_Tk_seen = 0
                a30_joint = Counter() if (want_a30_dist and A == 30) else None
                for l_idx in (0, 1):
                    mask = hc & (lanes == l_idx)
                    t_m = t_rel[mask]
                    mv = m_arr[mask]
                    T_k = np.bincount(t_m, minlength=ntiles)
                    Q_k = np.bincount(t_m, weights=mv, minlength=ntiles).astype(np.int64)
                    P_k = np.bincount(t_m[mv == 0], minlength=ntiles)
                    M_k = np.bincount(t_m[mv == 2], minlength=ntiles)
                    D_k = np.bincount(t_m[mv == 3], minlength=ntiles)
                    if len(T_k):
                        max_Tk_seen = max(max_Tk_seen, int(T_k.max()))
                    c_k = T_k - Q_k + M_k
                    phi_k = np.maximum(c_k, c_k & 1)
                    loss_k = P_k - phi_k
                    assert np.array_equal(loss_k, 2 * np.minimum(D_k, P_k // 2))
                    if A == 12 and hz >= 3:
                        assert int(T_k.max()) <= 2
                        assert int(loss_k.sum()) == 0
                    tot_P += int(P_k.sum())
                    tot_phi += int(phi_k.sum())
                    tot_loss += int(loss_k.sum())
                    tot_D += int(D_k.sum())
                    tot_M += int(M_k.sum())
                    if a30_joint is not None:
                        # Record exact distribution over (T_k, D_k, P_k)
                        for tk, dk, pk in zip(T_k.tolist(), D_k.tolist(), P_k.tolist()):
                            a30_joint[(tk, dk, pk)] += 1

                mr = Fraction(tot_loss, tot_P) if tot_P else Fraction(0)
                lnS2 = (math.log(S)) ** 2
                twoD_over_P = float(Fraction(2 * tot_D, tot_P)) if tot_P else 0.0
                cell_res[str(A)] = {
                    "max_Tk_per_chiral_cell": max_Tk_seen,
                    "P": tot_P,
                    "phi_cell": tot_phi,
                    "loss_cell": tot_loss,
                    "phi_cell_over_P": float(Fraction(tot_phi, tot_P)) if tot_P else None,
                    "miss_ratio_cell": float(mr),
                    "miss_ratio_cell_times_lnS2": float(mr) * lnS2,
                    "miss_ratio_cell_times_lnS2_over_2D_over_P": (float(mr) * lnS2 / twoD_over_P) if twoD_over_P > 0 else None,
                }
                if a30_joint is not None:
                    # Compute exact conditional probabilities on A=30 chiral cells
                    n_total = sum(a30_joint.values())
                    by_T = Counter()
                    by_T_Dge1 = Counter()
                    by_T_Dge1_Pge2 = Counter()
                    for (tk, dk, pk), cnt in a30_joint.items():
                        by_T[tk] += cnt
                        if dk >= 1:
                            by_T_Dge1[tk] += cnt
                            if pk >= 2:
                                by_T_Dge1_Pge2[tk] += cnt
                    T_ge2 = sum(v for k, v in by_T.items() if k >= 2)
                    T_ge2_D = sum(v for k, v in by_T_Dge1.items() if k >= 2)
                    T_ge3 = sum(v for k, v in by_T.items() if k >= 3)
                    T_ge3_D = sum(v for k, v in by_T_Dge1.items() if k >= 3)
                    T_ge3_DP2 = sum(v for k, v in by_T_Dge1_Pge2.items() if k >= 3)
                    a30_dist = {
                        "total_chiral_cells": n_total,
                        "T_k_histogram": {str(k): by_T[k] for k in sorted(by_T)},
                        "D_ge_1_by_T_k": {str(k): by_T_Dge1[k] for k in sorted(by_T)},
                        "D_ge_1_and_P_ge_2_by_T_k": {str(k): by_T_Dge1_Pge2[k] for k in sorted(by_T)},
                        "P_T_ge_3": frac_info(T_ge3, n_total),
                        "P_D_ge_1_given_T_ge_2": frac_info(T_ge2_D, T_ge2),
                        "P_D_ge_1_given_T_ge_3": frac_info(T_ge3_D, T_ge3),
                        "P_loss_cell_gt_0_given_T_ge_3": frac_info(T_ge3_DP2, T_ge3),
                        "P_loss_cell_gt_0_given_T_ge_3_and_D_ge_1": frac_info(T_ge3_DP2, T_ge3_D),
                    }

        out[str(h)] = {
            "hz": hz,
            "lanes": lane_res,
            "type2_dispersion": type2_info,
            "cells": cell_res,
            "A30_cell_occupancy_dist": a30_dist,
        }
    return out


def run_p2_d1():
    t0 = time.time()
    print("[P2-D1] Running Legendre Gate G6 Hybrid probe...")
    primes_1m = sieve_primes(1_000_000)

    # 1. Exact Buchstab u=4 asymptotic limit & comparison with Batch 23 (10^7..10^11)
    I_asymp = buchstab_distinct_triprime_integral(0.25, n_pts=4000)
    leg23 = json.loads((B23 / "legendre23.json").read_text())
    par23 = json.loads((B23 / "parity23.json").read_text())
    b23_curve = {}
    for S_str in ("10000000", "100000000", "1000000000", "10000000000", "100000000000"):
        S = int(S_str)
        p_tot = leg23[S_str]["owners"][0][0] + leg23[S_str]["owners"][1][0]
        b23_curve[S_str] = {}
        for h in (2, 4, 8):
            b1 = par23["shells"][S_str][f"1/{h}"]
            b3 = par23["shells"][S_str][f"3/{h}"]
            M = b1["mixed_square"] + b3["mixed_square"]
            D = b1["distinct_triprimes_from_owner_identity"] + b3["distinct_triprimes_from_owner_identity"]
            TQ = p_tot - M - 2 * D
            alpha_eff = math.log(h * math.isqrt(S)) / (2.0 * math.log(S))
            I_eff = buchstab_distinct_triprime_integral(alpha_eff, n_pts=1000)
            b23_curve[S_str][str(h)] = {
                "P": p_tot, "M": M, "D": D, "T_minus_Q": TQ,
                "actual_2D_over_P": 2.0 * D / p_tot,
                "buchstab_2I_alpha_eff": 2.0 * I_eff,
                "actual_TQ_over_P": TQ / p_tot,
                "buchstab_1_minus_2I_alpha_eff": 1.0 - 2.0 * I_eff,
            }

    # 2. Exact S_0(h) margins on S in [2, 2000] & exact S < h^6 mixed-triprime N-truncation boundary
    min_margins = {str(h): {"min_TQ": None, "min_TQ_at": None, "min_TQ_over_T": None, "min_TQ_over_T_at": None,
                            "min_TQ_over_P": None, "min_TQ_over_P_at": None, "last_zero_cap_S": 0}
                   for h in (2, 4, 8)}
    for S in range(2, 2001):
        res = analyze_legendre_shell_p2(S, primes_1m, hs=(2, 4, 8), anchors=())
        z = math.isqrt(S)
        for h in (2, 4, 8):
            hz = h * z
            cap = math.isqrt(((S + 1) * (S + 1)) // (hz + 1))
            rec = min_margins[str(h)]
            if cap <= hz:
                rec["last_zero_cap_S"] = S
            for lane in ("W+", "W-"):
                st = res[str(h)]["lanes"][lane]
                tq = st["T_minus_Q"]
                if rec["min_TQ"] is None or tq < rec["min_TQ"]:
                    rec["min_TQ"] = tq
                    rec["min_TQ_at"] = {"S": S, "lane": lane, "T": st["T"], "Q": st["Q"], "P": st["P"]}
                if st["margin_TQ_over_T"] is not None:
                    if rec["min_TQ_over_T"] is None or st["margin_TQ_over_T"] < rec["min_TQ_over_T"]:
                        rec["min_TQ_over_T"] = st["margin_TQ_over_T"]
                        rec["min_TQ_over_T_at"] = {"S": S, "lane": lane, "T": st["T"], "Q": st["Q"]}
                if st["margin_TQ_over_P"] is not None:
                    if rec["min_TQ_over_P"] is None or st["margin_TQ_over_P"] < rec["min_TQ_over_P"]:
                        rec["min_TQ_over_P"] = st["margin_TQ_over_P"]
                        rec["min_TQ_over_P_at"] = {"S": S, "lane": lane, "P": st["P"], "M": st["M"], "D": st["D"]}

    # Exact cap <= hz cutoff S_trunc(h) for h in {2, 4, 8} via exact integer binary search
    # Notice (S+1)^2 / (hz+1) < (hz+1)^2 <=> (S+1)^2 < (hz+1)^3; find largest S where cap <= hz
    exact_cap_cutoffs = {}
    for h in (2, 4, 8):
        # For large S, cap > hz once S > h^6 approximately; search exact transition around h^6
        hi_search = max(100, h ** 6 + 20 * (h ** 3) + 100)
        last_le = 0
        # Walk backwards from hi_search to find exact last S with cap <= hz
        for S_test in range(hi_search, 1, -1):
            z_t = math.isqrt(S_test)
            hz_t = h * z_t
            cap_t = math.isqrt(((S_test + 1) * (S_test + 1)) // (hz_t + 1))
            if cap_t <= hz_t:
                last_le = S_test
                break
        exact_cap_cutoffs[str(h)] = {
            "h_pow_6": h ** 6,
            "last_S_with_cap_le_hz": last_le,
            "first_S_always_cap_gt_hz": last_le + 1,
        }

    # 3. Full cellwise Phi^cell / P at A in {12, 30, 60, 210}, Type-II dispersion & A=30 cell dist across S=10^3..10^6
    scales = (1_000, 5_000, 10_000, 30_000, 100_000, 300_000, 1_000_000)
    scale_results = {}
    for S in scales:
        scale_results[str(S)] = analyze_legendre_shell_p2(
            S, primes_1m, hs=(2, 4, 8), anchors=(12, 30, 60, 210),
            want_a30_dist=(S in (10_000, 100_000, 1_000_000)),
            want_type2=True,
        )

    print(f"[P2-D1] Done in {time.time() - t0:.2f}s.")
    return {
        "buchstab_u4_asymptotic": {
            "I_asymp_D_over_P": I_asymp,
            "two_I_asymp_2D_over_P": 2.0 * I_asymp,
            "asymptotic_global_TQ_over_P_margin": 1.0 - 2.0 * I_asymp,
        },
        "batch23_1e7_to_1e11_vs_buchstab": b23_curve,
        "S0_margins_S2_to_2000": min_margins,
        "exact_mixed_triprime_truncation_boundary": exact_cap_cutoffs,
        "scales_1e3_to_1e6": scale_results,
    }


# ---------------------------------------------------------------------------
# P2-D2: Goldbach Growing-Aperture K-orial / 4*W_N Two-Bank Ratchet Hybrid
# ---------------------------------------------------------------------------

def run_p2_d2():
    t0 = time.time()
    print("[P2-D2] Probing Goldbach exact W_min(n) across n=12..20 + 4*W_N square-immunity + G2.62.1 F37...")

    # Pre-sieve primes up to iroot3(20! + 6000) ~ 1,345,000
    max_F_20 = math.factorial(20) + 10 + 5040
    max_cut_20 = iroot3(max_F_20) + 100
    primes_cut = sieve_primes(max_cut_20)
    odd_primes_cut = primes_cut[primes_cut > 2]
    inv2_cut = (odd_primes_cut + 1) // 2
    small_odd_p = odd_primes_cut[odd_primes_cut <= 1000]
    inv2_small = (small_odd_p + 1) // 2

    def fast_odd_primality_flags(start_odd: int, cnt: int) -> np.ndarray:
        """Return bool array of length cnt for odd numbers start_odd + 2*i being prime."""
        cand = np.ones(cnt, dtype=np.bool_)
        # Sieve out multiples of small odd primes <= 1000
        # start_odd + 2*i === 0 (mod p) => i === (-start_odd * inv2) % p
        if start_odd < 2:
            cand[0] = False
        rem = start_odd % small_odd_p
        i0s = (((-rem) % small_odd_p) * inv2_small) % small_odd_p
        for p, i0 in zip(small_odd_p.tolist(), i0s.tolist()):
            if i0 < cnt:
                first_val = start_odd + 2 * i0
                if first_val == p:
                    if i0 + p < cnt:
                        cand[i0 + p :: p] = False
                else:
                    cand[i0::p] = False
        idxs = np.flatnonzero(cand)
        for idx in idxs.tolist():
            if not is_prime_64(start_odd + 2 * idx):
                cand[idx] = False
        return cand

    def fast_upper_head_flags(y0: int, cnt: int, cut: int) -> np.ndarray:
        """
        Return bool array of length cnt where True iff y_i = y0 - 2*i has an odd prime factor <= cut.
        Uses exact integer vectorized residue sieve (no float).
        """
        head = np.zeros(cnt, dtype=np.bool_)
        # Restrict to odd primes <= cut
        hi_idx = int(np.searchsorted(odd_primes_cut, cut, side="right"))
        ps = odd_primes_cut[:hi_idx]
        invs = inv2_cut[:hi_idx]
        # Solve y0 - 2*i === 0 (mod p) => i === (y0 % p) * inv2 % p
        # Compute y0 % p safely for 64-bit+ Python int y0!
        # Since y0 can exceed int64 (20! ~ 2.43e18 < 2^62 fits in int64, wait 2^63-1 = 9.22e18 > 2.43e18!)
        # 20! + 5050 = 2,432,902,008,176,645,050 < 9,223,372,036,854,775,807 (fits in np.int64!)
        assert y0 < (1 << 62)
        i0s = ((np.int64(y0) % ps) * invs) % ps
        # Only primes with i0 < cnt can hit the window!
        hit_mask = i0s < cnt
        hit_ps = ps[hit_mask].tolist()
        hit_i0s = i0s[hit_mask].tolist()
        for p, i0 in zip(hit_ps, hit_i0s):
            head[i0::p] = True
        return head

    SHIFTS = (2, 24, 2310, 5040)
    RAILS = (0, 2, 4, 6, 8, 10)
    # K-orial / Half-Factorial / Primorial aperture ladder
    LADDER = (840, 2310, 5040, 10080, 15120, 20160, 30030, 45360, 60060, 90090, 120120, 150150, 180180, 210210, 240240)
    # Choose W_max(n) generously so W_min(n) is strictly interior
    W_MAX_BY_N = {
        12: 30030, 13: 30030, 14: 30030, 15: 60060,
        16: 60060, 17: 90090, 18: 120120, 19: 240240, 20: 180180,
    }

    # Precompute QR sets for primes up to 19 for exact 4*W_N square-immunity checks
    primes_le_20 = [2, 3, 5, 7, 11, 13, 17, 19]
    qr_sets = {p: set((a * a) % p for a in range(1, p)) for p in primes_le_20 if p >= 5}

    def is_sq_immune_mod_4WN(x: int, odd_ps_ge5: list[int]) -> tuple[bool, bool]:
        """Return (is_unit_1mod6_coprime, is_sq_immune) mod M_N = 4 * 6 * prod(odd_ps_ge5)."""
        if x % 6 != 1:
            return False, False
        for p in odd_ps_ge5:
            if x % p == 0:
                return False, False
        # Unit 1 mod 6 coprime to M_N: square mod M_N iff x%8==1 and x%p in QR(p) for all p
        is_sq = (x % 8 == 1) and all((x % p) in qr_sets[p] for p in odd_ps_ge5)
        return True, (not is_sq)

    n_results = {}
    for n in range(12, 21):
        base = math.factorial(n)
        ln_fact = sum(math.log(k) for k in range(1, n + 1))
        W_max = W_MAX_BY_N[n]
        cnt_max = W_max // 2  # odd addresses a + 2*i for 0 <= i < W/2 (exact half-open clip [a, a+W))

        ps_n_ge5 = [p for p in primes_le_20 if 5 <= p <= n]
        W_N = 6 * math.prod(ps_n_ge5)
        M_N = 4 * W_N
        theo_sq_immune_1mod6 = Fraction(1) - Fraction(1, 2 ** (len(ps_n_ge5) + 2))

        # Store per-window prefix arrays of (post_head, tail_loss, reserve, pa_pa)
        # We compute exact prefix sums for all 48 windows!
        ph_prefixes = []
        tl_prefixes = []
        res_prefixes = []
        papa_prefixes = []
        # Also store E02/E08 rail (F % 12 in {2, 8}) 4*W_N square-immunity stats for W_min
        win_meta = []
        win_papa_xs = []

        for native in (False, True):
            origin = 3 * base // 8 + 1 if native else 10081
            # Lower primes shared across all 24 (r, d)
            l_prime = fast_odd_primality_flags(origin, cnt_max)
            l_idxs = np.flatnonzero(l_prime)

            # Cache o_prime per rail r
            o_cache = {}
            for r in RAILS:
                E = base + r
                # Only need primality of E - x at indices where l_prime is True!
                o_p = np.zeros(cnt_max, dtype=np.bool_)
                for idx in l_idxs.tolist():
                    if is_prime_64(E - (origin + 2 * idx)):
                        o_p[idx] = True
                o_cache[r] = o_p

            # Cache head_hit and f_prime (at l_idxs) per distinct F
            f_head_cache = {}
            f_prime_cache = {}
            for r in RAILS:
                E = base + r
                o_p = o_cache[r]
                for d in SHIFTS:
                    F = E + d
                    if F not in f_head_cache:
                        y0 = F - origin
                        cut = iroot3(y0)
                        f_head_cache[F] = fast_upper_head_flags(y0, cnt_max, cut)
                        fp = np.zeros(cnt_max, dtype=np.bool_)
                        for idx in l_idxs.tolist():
                            if not f_head_cache[F][idx]:
                                if is_prime_64(F - (origin + 2 * idx)):
                                    fp[idx] = True
                        f_prime_cache[F] = fp

                    head_hit = f_head_cache[F]
                    f_p = f_prime_cache[F]

                    # Build exact two-bank post-head, tail_loss, reserve, and pure PA-PA flags
                    ph_arr = np.zeros(cnt_max, dtype=np.int32)
                    tl_arr = np.zeros(cnt_max, dtype=np.int32)
                    res_arr = np.zeros(cnt_max, dtype=np.int32)
                    papa_arr = np.zeros(cnt_max, dtype=np.int32)
                    papa_list = []

                    for idx in l_idxs.tolist():
                        x = origin + 2 * idx
                        if f_p[idx]:
                            papa_arr[idx] = 1
                            papa_list.append((idx, x))
                        is_h = bool(o_p[idx])
                        is_r = (not is_h) and (math.gcd(E - x, d) == 1)
                        if not (is_h or is_r):
                            continue
                        if head_hit[idx]:
                            continue
                        ph_arr[idx] = 1
                        if f_p[idx]:
                            res_arr[idx] = 1
                        else:
                            tl_arr[idx] = 1

                    ph_prefixes.append(np.cumsum(ph_arr))
                    tl_prefixes.append(np.cumsum(tl_arr))
                    res_prefixes.append(np.cumsum(res_arr))
                    papa_prefixes.append(np.cumsum(papa_arr))
                    win_meta.append((native, r, d, F, origin))
                    win_papa_xs.append(papa_list)

        ph_mat = np.vstack(ph_prefixes)    # shape (48, cnt_max)
        tl_mat = np.vstack(tl_prefixes)
        res_mat = np.vstack(res_prefixes)
        papa_mat = np.vstack(papa_prefixes)

        # Find exact minimum even W (2*k) where:
        # (a) all 48 windows have reserve >= 1
        # (b) all 48 windows have reserve >= 1 AND 2 * tl < ph (strictly < 1/2!)
        # Note: strictly W_min_even is the SMALLEST W from which it holds AT W (pointwise),
        # AND we also compute W_persist (smallest W such that it holds for ALL W' in [W, W_max]!)
        ok_res = np.all(res_mat >= 1, axis=0)
        ok_both = ok_res & np.all((ph_mat > 0) & (2 * tl_mat < ph_mat), axis=0)

        def first_true_W(mask_arr):
            idxs = np.flatnonzero(mask_arr)
            return int(2 * (int(idxs[0]) + 1)) if len(idxs) else None

        def persist_true_W(mask_arr):
            # Last False index + 1
            falses = np.flatnonzero(~mask_arr)
            if len(falses) == 0:
                return 2
            last_f = int(falses[-1])
            if last_f + 1 < len(mask_arr):
                return int(2 * (last_f + 2))
            return None

        # Multiples of 840 (Half-Factorial 7!/3!)
        step840_idxs = np.arange(419, cnt_max, 420)  # W = 840, 1680, ... => k = 420, 840, ... => idx = k - 1
        ok_both_840 = ok_both[step840_idxs]
        w_min_840_first = int(2 * (int(step840_idxs[np.flatnonzero(ok_both_840)[0]]) + 1)) if np.any(ok_both_840) else None
        falses_840 = np.flatnonzero(~ok_both_840)
        if len(falses_840) == 0:
            w_min_840_persist = 840
        elif int(falses_840[-1]) + 1 < len(step840_idxs):
            w_min_840_persist = int(2 * (int(step840_idxs[int(falses_840[-1]) + 1]) + 1))
        else:
            w_min_840_persist = None

        # Evaluate ladder rungs <= W_max
        ladder_stats = {}
        w_min_ladder = None
        for W in LADDER:
            if W > W_max:
                continue
            k_idx = W // 2 - 1
            zr = int(np.count_nonzero(res_mat[:, k_idx] == 0))
            min_r = int(res_mat[:, k_idx].min())
            min_papa = int(papa_mat[:, k_idx].min())
            tot_papa = int(papa_mat[:, k_idx].sum())
            # Exact max loss fraction
            max_lf = Fraction(0)
            gt_half = 0
            for w_i in range(48):
                ph_v = int(ph_mat[w_i, k_idx])
                tl_v = int(tl_mat[w_i, k_idx])
                if ph_v > 0:
                    lf = Fraction(tl_v, ph_v)
                    if lf >= Fraction(1, 2):
                        gt_half += 1
                    if lf > max_lf:
                        max_lf = lf
            passes = (zr == 0) and (gt_half == 0)
            if passes and w_min_ladder is None:
                w_min_ladder = W
            ladder_stats[str(W)] = {
                "zero_reserve": zr,
                "min_reserve": min_r,
                "loss_ge_half_count": gt_half,
                "max_loss_frac": f"{max_lf.numerator}/{max_lf.denominator}",
                "max_loss_float": float(max_lf),
                "min_PA_PA": min_papa,
                "sum_PA_PA_48win": tot_papa,
                "passes_both": passes,
            }

        # Exact 4*W_N square-immune survivor density vs pure PA-PA inside W_eval = w_min_840_persist or W_max
        W_eval = w_min_840_persist if w_min_840_persist is not None else W_max
        cnt_eval = W_eval // 2
        # Check on E02/E08 targets (F % 12 in {2, 8}) across the 48 windows!
        u1m6_tot = u1m6_sq_imm = u1m6_bilat_sq_imm = 0
        papa_on_1m6 = papa_sq_imm = papa_bilat_sq_imm = 0
        papa_all_e0208 = 0
        e0208_wins = 0
        for w_i, (native, r, d, F, origin) in enumerate(win_meta):
            if F % 12 not in (2, 8):
                continue
            e0208_wins += 1
            # Count 1 mod 6 units coprime to M_N in [origin, origin + W_eval)
            # Step to first x >= origin with x % 6 == 1
            rem6 = (1 - origin) % 6
            first_1m6 = origin + rem6
            for x in range(first_1m6, origin + W_eval, 6):
                is_u, is_imm = is_sq_immune_mod_4WN(x, ps_n_ge5)
                if is_u:
                    u1m6_tot += 1
                    if is_imm:
                        u1m6_sq_imm += 1
                        _, is_imm_up = is_sq_immune_mod_4WN(F - x, ps_n_ge5)
                        if is_imm_up:
                            u1m6_bilat_sq_imm += 1
            for idx, x in win_papa_xs[w_i]:
                if idx >= cnt_eval:
                    break
                papa_all_e0208 += 1
                is_u, is_imm = is_sq_immune_mod_4WN(x, ps_n_ge5)
                if is_u:
                    papa_on_1m6 += 1
                    if is_imm:
                        papa_sq_imm += 1
                        _, is_imm_up = is_sq_immune_mod_4WN(F - x, ps_n_ge5)
                        if is_imm_up:
                            papa_bilat_sq_imm += 1

        w_ev_first = first_true_W(ok_both)
        w_ev_persist = persist_true_W(ok_both)
        w_res_persist = persist_true_W(ok_res)

        n_results[str(n)] = {
            "ln_n_fact": ln_fact,
            "ln_n_fact_sq": ln_fact ** 2,
            "W_max_scanned": W_max,
            "W_min_zero_res_persist": w_res_persist,
            "W_min_both_even_first": w_ev_first,
            "W_min_both_even_persist": w_ev_persist,
            "W_min_both_840_first": w_min_840_first,
            "W_min_both_840_persist": w_min_840_persist,
            "W_min_both_ladder": w_min_ladder,
            "C_even_persist_over_ln2": (w_ev_persist / (ln_fact ** 2)) if w_ev_persist else None,
            "C_840_persist_over_ln2": (w_min_840_persist / (ln_fact ** 2)) if w_min_840_persist else None,
            "ladder": ladder_stats,
            "four_WN_vs_PAPA_at_Weval": {
                "W_eval": W_eval,
                "M_N": M_N,
                "primes_ge5_in_WN": ps_n_ge5,
                "e02_e08_windows": e0208_wins,
                "theoretical_1mod6_sq_immune_density": float(theo_sq_immune_1mod6),
                "u1m6_units_in_clip": u1m6_tot,
                "u1m6_sq_immune_in_clip": u1m6_sq_imm,
                "empirical_1mod6_sq_immune_density": frac_info(u1m6_sq_imm, u1m6_tot),
                "u1m6_bilateral_sq_immune_in_clip": u1m6_bilat_sq_imm,
                "papa_all_e0208": papa_all_e0208,
                "papa_on_1mod6_units": papa_on_1m6,
                "papa_sq_immune_lower": papa_sq_imm,
                "papa_sq_immune_bilateral": papa_bilat_sq_imm,
                "papa_sq_immune_fraction_of_1m6_papa": frac_info(papa_sq_imm, papa_on_1m6),
                "papa_bilat_sq_immune_fraction_of_1m6_papa": frac_info(papa_bilat_sq_imm, papa_on_1m6),
            },
        }

    # Verify G2.62.1 general-gcd F37 pulse transport on K-orial anchors A in {840, 30030, 60060}
    f37_checks = 0
    f37_anchors = (840, 30030, 60060)
    odd_ps_test = [p for p in sieve_primes(100).tolist() if p > 2]
    for A in f37_anchors:
        for p in odd_ps_test:
            pe = p
            while pe <= 500:
                g = math.gcd(A, pe)
                q_red = pe // g
                # Check: A * (t + q_red) + r === A * t + r (mod pe) AND A * k === 0 (mod pe) <=> q_red | k
                assert (A * q_red) % pe == 0
                if q_red > 1:
                    # Minimal positive period
                    assert (A * (q_red - 1)) % pe != 0
                # Check general-gcd phase shift on a concrete E = 12! + 2
                E_test = math.factorial(12) + 2
                r_test = 1
                # If g | E_test, then A*t_shift === E_test (mod pe) has a unique solution mod q_red
                if E_test % g == 0:
                    A_red = A // g
                    E_red = E_test // g
                    t_shift = (E_red * pow(A_red, -1, q_red)) % q_red
                    assert (A * t_shift - E_test) % pe == 0
                f37_checks += 1
                pe *= p

    print(f"[P2-D2] Done in {time.time() - t0:.2f}s.")
    return {
        "buchstab_u3_survival": 1.0 / (1.0 + math.log(2.0)),
        "buchstab_u3_loss": math.log(2.0) / (1.0 + math.log(2.0)),
        "G2_62_1_general_gcd_F37_verified_cases": f37_checks,
        "by_n_12_to_20": n_results,
    }


# ---------------------------------------------------------------------------
# P2-D3: Twin Primes p >= 37 Portfolio Dichotomy + B < 0 vs B > 0 Classification
# ---------------------------------------------------------------------------

def run_p2_d3():
    t0 = time.time()
    print("[P2-D3] Analyzing Twin Primes ramification spike & B<0 vs B>0 sign-flip law...")
    tw_meta = json.loads((B23 / "twins23.json").read_text())
    tw_ports = json.loads(gzip.decompress((B23 / "twins23_portfolios.json.gz").read_bytes()))
    tw_thirds = json.loads(gzip.decompress((B23 / "twins23_thirds.json.gz").read_bytes()))

    # 1. Exact algebraic ramification formulas for each shared prime p
    def sigma_ram(p: int) -> float:
        return math.sqrt((p - 1) * (6 * p - 16)) / ((p - 2) ** 2)

    def theta_crit(p: int) -> float:
        return 1.0 - ((p - 2) / p) * (1.0 - sigma_ram(p))

    def V_over_s2_ram(p: int) -> Fraction:
        return Fraction(6 * p - 16, (p - 2) ** 4)

    # Exact verification of the finite-set ramification vector r_t on Z/pZ for all shared primes!
    shared_primes = sorted({port[0] for port in tw_ports})
    ram_table = {}
    for p in shared_primes:
        R_p = set(range(p)) - {0, (p - 2) % p}
        r_vec = [sum(1 for a in R_p if (a + t) % p in R_p) for t in range(p)]
        s_r = sum(r_vec)
        V_r = p * sum(v * v for v in r_vec) - s_r * s_r
        assert s_r == (p - 2) ** 2
        assert V_r == 6 * p - 16
        assert r_vec[0] == p - 2
        ram_table[str(p)] = {
            "s_r": s_r,
            "V_r": V_r,
            "V_over_s2_ram": frac_info(V_r, s_r * s_r),
            "origin_boost_p_over_p_minus_2": frac_info(p, p - 2),
            "sigma_ram": sigma_ram(p),
            "theta_crit": theta_crit(p),
            "one_over_p": float(Fraction(1, p)),
        }

    # 2. All 27 inherited portfolios (21 pairs + 6 triples) across h in {2,4,8}, q in [31,199]
    # Measure: sigma_var vs sigma_ram(p), lam_loss, floor_min/L, V/s^2, V/N^2, twin fraction theta_twin, pass/fail
    portfolio_summary = []
    for ti in range(27):
        p, ds, stride, scales = tw_ports[ti]
        sr = sigma_ram(p)
        tc = theta_crit(p)
        per_ch = {}
        for j, ch_name in ((0, "odd"), (1, "through13"), (2, "rough")):
            pass_cnt = {2: 0, 4: 0, 8: 0}
            tot_cnt = {2: 0, 4: 0, 8: 0}
            min_fl_over_L = None
            max_lam_plus_sig = None
            max_sig_h8 = None
            min_sig_h8_prough = None
            max_sig_h8_prough = None
            min_theta_twin_h8 = None
            q199_h8 = None
            for h, q, measured, tracked in scales:
                N, s, V, L, fl, sur = measured[j]
                tot_cnt[h] += 1
                if sur > 0:
                    pass_cnt[h] += 1
                lam = p * L / s
                sig = math.sqrt((p - 1) * V) / s
                fl_over_L = fl / L if L > 0 else None
                # Exact scoring prime pairs at origin = win = x_0 - L; tracked[j][1] has winner chiral mass
                win = sum(lane[0] for lane in tracked[j][1]) if tracked[j][1] is not None else 0
                x0 = L + win
                theta_twin = win / x0 if x0 > 0 else 0.0
                if fl_over_L is not None:
                    min_fl_over_L = fl_over_L if min_fl_over_L is None else min(min_fl_over_L, fl_over_L)
                ls = lam + sig
                max_lam_plus_sig = ls if max_lam_plus_sig is None else max(max_lam_plus_sig, ls)
                if h == 8:
                    max_sig_h8 = sig if max_sig_h8 is None else max(max_sig_h8, sig)
                    min_theta_twin_h8 = theta_twin if min_theta_twin_h8 is None else min(min_theta_twin_h8, theta_twin)
                    if (ch_name == "rough" and p <= q) or (ch_name == "through13" and p <= 13):
                        min_sig_h8_prough = sig if min_sig_h8_prough is None else min(min_sig_h8_prough, sig)
                        max_sig_h8_prough = sig if max_sig_h8_prough is None else max(max_sig_h8_prough, sig)
                if h == 8 and q == 199:
                    q199_h8 = {
                        "N": N, "s": s, "V": V, "L": L, "win": win, "x0": x0,
                        "floor": fl, "surplus": sur,
                        "floor_over_L": fl_over_L,
                        "theta_twin": theta_twin,
                        "theta_crit_p": tc,
                        "theta_margin": theta_twin - tc,
                        "lam": lam, "sig": sig, "lam_plus_sig": ls,
                        "sig_over_sigma_ram": sig / sr,
                        "V_over_s2": V / (s * s),
                        "V_over_N2": V / (N * N),
                        "p_x0_over_s": p * x0 / s,
                        "is_p_rough": (ch_name == "rough" and p <= q) or (ch_name == "through13" and p <= 13),
                    }
            per_ch[ch_name] = {
                "pass_h2_h4_h8": [pass_cnt[2], pass_cnt[4], pass_cnt[8]],
                "min_floor_over_L_all_h_q": min_fl_over_L,
                "max_lam_plus_sig_all_h_q": max_lam_plus_sig,
                "min_theta_twin_h8": min_theta_twin_h8,
                "prough_sig_range_h8": [min_sig_h8_prough, max_sig_h8_prough] if min_sig_h8_prough is not None else None,
                "q199_h8": q199_h8,
            }
        portfolio_summary.append({
            "ti": ti, "p": p, "k": len(ds), "conductors": ds, "stride": stride,
            "sigma_ram": sr, "theta_crit": tc,
            "channels": per_ch,
        })

    # 3. Exact B < 0 vs B > 0 carrier classification & quantitative check of B/V_x and corr = B/sqrt(V_x V_z)
    port_lookup = {}
    for ti, port in enumerate(tw_ports):
        p, ds, stride, scales = port
        for h, q, measured, tracked in scales:
            for j, st in enumerate(measured):
                port_lookup[(ti, h, q, j)] = (p, st, tracked[j])

    b_stats = defaultdict(lambda: {
        "trials": 0, "B_neg": 0, "B_pos": 0, "repairs": 0,
        "corrs": [], "B_over_Vx": [], "twoB_plus_Vz_over_Vx": [],
        "p_set": set(),
    })
    odd_single_B_pos_case = None
    for rec in tw_thirds:
        ix, h, q, j, old_sur, tested = rec
        ch = tw_meta["channels"][j]
        p, st_old, _ = port_lookup[(ix, h, q, j)]
        N_x, s_x, V_x, L_x, fl_x, sur_x = st_old
        for d, ti_new, N_z, V_z, cross, gain0, L_z, fl_gain, sur_new in tested:
            B = cross // 2
            corr = B / math.sqrt(V_x * V_z) if (V_x > 0 and V_z > 0) else 0.0
            b_over_vx = B / V_x if V_x > 0 else 0.0
            dvar_over_vx = (cross + V_z) / V_x if V_x > 0 else 0.0
            for key in (ch, f"h{h}_{ch}"):
                st = b_stats[key]
                st["trials"] += 1
                if B < 0:
                    st["B_neg"] += 1
                elif B > 0:
                    st["B_pos"] += 1
                if sur_new > 0:
                    st["repairs"] += 1
                st["corrs"].append(corr)
                st["B_over_Vx"].append(b_over_vx)
                st["twoB_plus_Vz_over_Vx"].append(dvar_over_vx)
                st["p_set"].add(p)
            if ch == "odd" and B > 0:
                odd_single_B_pos_case = {
                    "ix": ix, "p": p, "h": h, "q": q, "d": d, "ti_new": ti_new,
                    "V_x": V_x, "V_z": V_z, "B": B, "corr": corr, "B_over_Vx": b_over_vx,
                    "old_sur": old_sur, "sur_new": sur_new,
                }

    b_class_summary = {}
    for key, st in sorted(b_stats.items()):
        cs = sorted(st["corrs"])
        bvx = sorted(st["B_over_Vx"])
        dvx = sorted(st["twoB_plus_Vz_over_Vx"])
        mid = len(cs) // 2
        b_class_summary[key] = {
            "trials": st["trials"],
            "B_neg": st["B_neg"],
            "B_pos": st["B_pos"],
            "repairs": st["repairs"],
            "primes_tested": sorted(st["p_set"]),
            "corr_min": cs[0], "corr_median": cs[mid], "corr_max": cs[-1],
            "B_over_Vx_min": bvx[0], "B_over_Vx_median": bvx[mid], "B_over_Vx_max": bvx[-1],
            "deltaV_over_Vx_median": dvx[mid],
        }

    # 4. Also inspect ALL 18 extension triples (ti = 27..44) on rough & through13 at h=8, q=199
    ext_summary = []
    for ti in range(27, len(tw_ports)):
        p, ds, stride, scales = tw_ports[ti]
        pass_r8 = sum(1 for h, q, m, _ in scales if h == 8 and m[2][-1] > 0)
        pass_t8 = sum(1 for h, q, m, _ in scales if h == 8 and m[1][-1] > 0)
        rec = [s for s in scales if s[0] == 8 and s[1] == 199][0]
        N, s, V, L, fl, sur = rec[2][2]
        ext_summary.append({
            "ti": ti, "p": p, "conductors": ds,
            "rough_h8_pass_of_36": pass_r8,
            "through13_h8_pass_of_36": pass_t8,
            "q199_h8_rough_lam": p * L / s,
            "q199_h8_rough_sig": math.sqrt((p - 1) * V) / s,
            "q199_h8_rough_sur": sur,
        })

    # 5. Summary dichotomy check: p = 13 vs p in {17, 23} vs p >= 37 on rough & through13
    dichotomy = {
        "p_eq_13_pairs": [x for x in portfolio_summary if x["k"] == 2 and x["p"] == 13],
        "p_17_23_pairs_min_margin_h8_q199": [
            {
                "ti": x["ti"], "p": x["p"],
                "rough_sum": x["channels"]["rough"]["q199_h8"]["lam_plus_sig"],
                "rough_margin": 1.0 - x["channels"]["rough"]["q199_h8"]["lam_plus_sig"],
                "rough_floor_over_L": x["channels"]["rough"]["min_floor_over_L_all_h_q"],
                "t13_floor_over_L": x["channels"]["through13"]["min_floor_over_L_all_h_q"],
            }
            for x in portfolio_summary if x["k"] == 2 and x["p"] in (17, 23)
        ],
        "p_ge_37_pairs_count": sum(1 for x in portfolio_summary if x["k"] == 2 and x["p"] >= 37),
        "p_ge_37_pairs_rough_all_pass": all(
            x["channels"]["rough"]["pass_h2_h4_h8"] == [36, 36, 36]
            for x in portfolio_summary if x["k"] == 2 and x["p"] >= 37
        ),
        "p_ge_37_pairs_through13_all_pass": all(
            x["channels"]["through13"]["pass_h2_h4_h8"] == [36, 36, 36]
            for x in portfolio_summary if x["k"] == 2 and x["p"] >= 37
        ),
        "p_ge_37_pairs_worst_rough_lam_plus_sig": max(
            x["channels"]["rough"]["max_lam_plus_sig_all_h_q"]
            for x in portfolio_summary if x["k"] == 2 and x["p"] >= 37
        ),
        "p_ge_37_pairs_min_rough_floor_over_L": min(
            x["channels"]["rough"]["min_floor_over_L_all_h_q"]
            for x in portfolio_summary if x["k"] == 2 and x["p"] >= 37
        ),
        "p_ge_37_pairs_min_t13_floor_over_L": min(
            x["channels"]["through13"]["min_floor_over_L_all_h_q"]
            for x in portfolio_summary if x["k"] == 2 and x["p"] >= 37
        ),
    }

    print(f"[P2-D3] Done in {time.time() - t0:.2f}s.")
    return {
        "exact_ramification_spike_table": ram_table,
        "inherited_27_portfolios": portfolio_summary,
        "extension_18_triples_h8": ext_summary,
        "B_sign_and_corr_classification": b_class_summary,
        "odd_single_B_pos_case": odd_single_B_pos_case,
        "dichotomy_summary": dichotomy,
    }


def main():
    t_start = time.time()
    out = {
        "P2_D1_legendre_G6_hybrid": run_p2_d1(),
        "P2_D2_goldbach_growing_aperture_4WN": run_p2_d2(),
        "P2_D3_twins_ramification_dichotomy_B_sign": run_p2_d3(),
    }
    out["total_runtime_seconds"] = round(time.time() - t_start, 3)
    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"ALL DONE in {out['total_runtime_seconds']}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
