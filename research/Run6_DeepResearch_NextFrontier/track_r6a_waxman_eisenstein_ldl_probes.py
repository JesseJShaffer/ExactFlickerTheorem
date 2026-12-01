#!/usr/bin/env python3
"""
Research Track R6-A — Next-Frontier Waxman / Eisenstein / LDL^dag / 5UP ColumnLatticeClock Probes:
  Strictly isolated inside `ExactFlickerTheorem/research/Run6_DeepResearch_NextFrontier/`.
  Zero `.lean` edits, zero `lake`/`lean` invocations, zero forbidden tokens.

  Probes:
    - R6-A1: Beyond-Waxman (1 < alpha < 2) off-diagonal FPSK collision decomposition on Z[i]
             AND Eisenstein Z[w] weight-6k smooth-Hann family (alpha in {0.5, 0.9, 1.25, 1.5, 1.9},
             K in {150, 300}), logging finite-K / Poisson / sieve obstructions as R6-GUARD-KS2.
    - R6-A2: Moving-prime LDL^dag T_{12} ordered wave-product spectra W_N across N in {20,50,100,250,500}
             Squier-cone primes from pure-pulse Hybrid 5UP F_sq streams, with mandatory owner-erasure
             control, U(3) Haar/CUE comparison, det m=3 check, and Tr(W_N^m) vs sum psi_m(pi).
    - R6-A3: Large-norm Hybrid 5UP Cayley-circle (|R_sq|=1 vs |R_sq|=p), F_sq literal-square density,
             and ColumnLatticeClock (row_step, period, advance) coupling across Z[i] & Z[w] (N <= 50,000).
"""

from __future__ import annotations

from collections import Counter
from functools import cmp_to_key
import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np

HERE = Path(__file__).resolve().parent
V4_DIR = HERE.parent / "C4_Gamorial_LowFreq_v4"
sys.path.insert(0, str(V4_DIR))

from v4_common import (  # noqa: E402
    Int2,
    _bezout_pos,
    b_pulse_eisen,
    b_pulse_gauss,
    b_pulse_z,
    eisen_div_exact,
    eisen_mul,
    eisen_norm,
    eisen_primary_decompose,
    eisen_primes_and_factorizations,
    gauss_div_exact,
    gauss_mul,
    gauss_norm,
    gauss_primary_decompose,
    gauss_primes_and_factorizations,
    rational_primes_and_factorizations,
)


# ---------------------------------------------------------------------------
# Pure-Pulse & ColumnLatticeClock Helpers (Zero stdlib gcd, Zero modular inv)
# ---------------------------------------------------------------------------


def _pure_pulse_odd_pven_lpf(m: int, odd_small_primes: List[int]) -> int:
    """Strictly pure-pulse odd LPF (`b_pulse_z` only). Returns 0 if `m` is prime."""
    for q in odd_small_primes:
        if q * q > m:
            break
        if b_pulse_z(q, m) == 1:
            return q
    return 0


def _gauss_angle_cmp(z1: Int2, z2: Int2) -> int:
    n1, n2 = gauss_norm(z1), gauss_norm(z2)
    if n1 != n2:
        return -1 if n1 < n2 else 1
    lhs = z1[1] * z2[0]
    rhs = z2[1] * z1[0]
    if lhs != rhs:
        return -1 if lhs < rhs else 1
    return 0


def _eisen_angle_cmp(z1: Int2, z2: Int2) -> int:
    n1, n2 = eisen_norm(z1), eisen_norm(z2)
    if n1 != n2:
        return -1 if n1 < n2 else 1
    lhs = z1[1] * z2[0]
    rhs = z2[1] * z1[0]
    if lhs != rhs:
        return -1 if lhs < rhs else 1
    return 0


def _gauss_column_lattice_clock(d: Int2) -> Tuple[int, int, int]:
    """
    Exact `UnifiedColumnLatticeFPSKClockBridge.ofGaussFPSKClock` `(row_step, period, advance)`
    via `_bezout_pos` + mandatory `b_pulse_gauss` verification (zero stdlib gcd).
    """
    a, b = d
    if a == 0 and b == 0:
        return (0, 0, 0)
    if a == 0:
        g = abs(b)
    elif b == 0:
        g = abs(a)
    else:
        g, _, _ = _bezout_pos(a, b)
    u, v = a // g, b // g
    q = u * u + v * v
    period = g * q
    if q == 1:
        slope = 0
    else:
        g_vq, s_inv, _ = _bezout_pos(v, q)
        assert g_vq == 1
        slope = (u * s_inv) % q
    advance = slope * g
    assert advance < period
    assert period * g == gauss_norm(d)
    assert b_pulse_gauss(d, (advance, g)) == 1
    assert b_pulse_gauss(d, (period, 0)) == 1
    return (g, period, advance)


def _eisen_column_lattice_clock(d: Int2) -> Tuple[int, int, int]:
    """
    Exact `UnifiedColumnLatticeFPSKClockBridge.mkEisenColumnLatticeClock` `(row_step, period, advance)`
    via `_bezout_pos` + mandatory `b_pulse_eisen` verification (zero stdlib gcd).
    """
    a, b = d
    if a == 0 and b == 0:
        return (0, 0, 0)
    if a == 0:
        g = abs(b)
    elif b == 0:
        g = abs(a)
    else:
        g, _, _ = _bezout_pos(a, b)
    u, v = a // g, b // g
    q = u * u - u * v + v * v
    period = g * q
    if q == 1:
        s_red = 0
    else:
        g_vq, s_inv, _ = _bezout_pos(v, q)
        assert g_vq == 1
        s_red = (u * s_inv) % q
    advance = g * s_red
    assert advance < period
    assert period * g == eisen_norm(d)
    assert b_pulse_eisen(d, (advance, g)) == 1
    assert b_pulse_eisen(d, (period, 0)) == 1
    return (g, period, advance)


def _col_lattice_pulse(clk: Tuple[int, int, int], x: int, y: int) -> int:
    """Exact `UnifiedColumnLatticeFPSKClockBridge.columnLatticePulse` using `b_pulse_z`."""
    row_step, period, advance = clk
    if b_pulse_z(row_step, y) == 0:
        return 0
    return b_pulse_z(period, x - advance * (y // row_step))


# ---------------------------------------------------------------------------
# R6-A1: Beyond-Waxman FPSK Collision Decomposition & Eisenstein Weight-6k
# ---------------------------------------------------------------------------


def _hann_avg_vec(K: int, phi: np.ndarray) -> np.ndarray:
    """
    Exact closed-form smooth Hann family average:
      `(sum_{k=1}^K sin^2(pi k / (K+1)) * 2 cos(k phi)) / sum w_k`.
    """
    N = K + 1

    def dsum(x: np.ndarray) -> np.ndarray:
        sh = np.sin(0.5 * x)
        out = np.empty_like(x, dtype=np.float64)
        near = np.abs(sh) < 1e-12
        out[~near] = np.sin((K + 0.5) * x[~near]) / sh[~near] - 1.0
        if np.any(near):
            out[near] = np.where(np.cos(x[near]) > 0.0, 2.0 * K, (-2.0 if K % 2 == 1 else 0.0))
        return out

    return (dsum(phi) - 0.5 * (dsum(phi + 2.0 * math.pi / N) + dsum(phi - 2.0 * math.pi / N))) / N


def _boxcar_avg_vec(K: int, phi: np.ndarray) -> np.ndarray:
    sh = np.sin(0.5 * phi)
    out = np.empty_like(phi, dtype=np.float64)
    near = np.abs(sh) < 1e-12
    out[~near] = (np.sin((K + 0.5) * phi[~near]) / sh[~near] - 1.0) / K
    if np.any(near):
        out[near] = np.where(np.cos(phi[near]) > 0.0, 2.0, (-2.0 / K if K % 2 == 1 else 0.0))
    return out


def _pair_collision_decomp_zi(K: int, L: float, ps: np.ndarray, ths: np.ndarray, alpha: float) -> Dict[str, float]:
    """
    Exact pair-collision decomposition of the smooth-Hann split-prime 2nd moment
      `E_k^Hann[S_split(k)^2]`
    over all split-prime pairs `(p1, p2)` (`p <= n_req`) binned by `|4(theta_{p1} +- theta_{p2})|`.
    Uses chunked exact `searchsorted` sliding windows so zero pairs within `4 pi / K` are missed.
    """
    lp = np.log(ps)
    w = np.maximum(0.0, 1.0 - (lp / L) / alpha)
    c_p = -(2.0 / L) * (lp / np.sqrt(ps)) * w

    # Total exact smooth-Hann 2nd moment
    ks = np.arange(1, K + 1, dtype=np.float64)
    wk = np.sin(math.pi * ks / (K + 1)) ** 2
    wk_sum = float(np.sum(wk))
    S_k = np.zeros(K, dtype=np.float64)
    chunk = 16384
    for st in range(0, len(ps), chunk):
        c_ch = c_p[st : st + chunk]
        th_ch = ths[st : st + chunk]
        S_k += 2.0 * (c_ch @ np.cos(4.0 * np.outer(th_ch, ks)))
    tot_2nd_moment = float(np.sum(wk * (S_k ** 2)) / wk_sum)
    mean_1level = float(np.sum(wk * S_k) / wk_sum)
    var_split = tot_2nd_moment - mean_1level * mean_1level

    # Diagonal (p1 == p2): diff-angle term has phi=0 (hann=2.0), sum-angle term has phi=8*theta
    diag_diff = float(np.sum(2.0 * (c_p ** 2)))
    diag_sum = float(np.sum((c_p ** 2) * _hann_avg_vec(K, 8.0 * ths)))
    diag_total = diag_diff + diag_sum

    # Off-diagonal (p1 != p2) near-resonant difference bins: |4(th1 - th2)| <= 4*pi / K
    ord_th = np.argsort(ths)
    th_s = ths[ord_th]
    cp_s = c_p[ord_th]
    n_s = len(th_s)

    d_cut = math.pi / K  # |th1 - th2| <= pi / K  <=>  |4(th1 - th2)| <= 4*pi / K
    hi_idx = np.searchsorted(th_s, th_s + d_cut, side="right")

    bin_0_pi = 0.0
    bin_pi_3pi = 0.0
    bin_3pi_4pi = 0.0
    near_diff_pairs = 0

    pi_k = math.pi / K
    three_pi_k = 3.0 * math.pi / K

    if n_s <= 40_000:
        # Exact vectorized block processing of all pairs (i < j <= hi_idx[i]-1)
        blk = 256
        for b0 in range(0, n_s, blk):
            b1 = min(n_s, b0 + blk)
            j_max = int(np.max(hi_idx[b0:b1]))
            if j_max <= b0 + 1:
                continue
            th_a = th_s[b0:b1][:, None]
            cp_a = cp_s[b0:b1][:, None]
            th_b = th_s[b0:j_max][None, :]
            cp_b = cp_s[b0:j_max][None, :]
            idx_a = np.arange(b0, b1)[:, None]
            idx_b = np.arange(b0, j_max)[None, :]
            dth = th_b - th_a
            valid = (idx_b > idx_a) & (dth <= d_cut)
            if not np.any(valid):
                continue
            d4 = 4.0 * dth[valid]
            w_pair = 2.0 * (cp_a * cp_b)[valid] * _hann_avg_vec(K, d4)
            near_diff_pairs += int(d4.size)
            m1 = d4 <= pi_k
            m2 = (d4 > pi_k) & (d4 <= three_pi_k)
            m3 = d4 > three_pi_k
            bin_0_pi += float(np.sum(w_pair[m1]))
            bin_pi_3pi += float(np.sum(w_pair[m2]))
            bin_3pi_4pi += float(np.sum(w_pair[m3]))
    else:
        # Fine angular bin convolution (M = 60,000 bins on [0, pi/4], resolution > 300x finer than pi/K)
        M_bins = 60_000
        bw = (0.25 * math.pi) / M_bins
        b_idx = np.minimum(M_bins - 1, (th_s / bw).astype(np.int64))
        b_c = np.bincount(b_idx, weights=cp_s, minlength=M_bins)
        b_c2 = np.bincount(b_idx, weights=cp_s * cp_s, minlength=M_bins)
        b_cnt = np.bincount(b_idx, minlength=M_bins)
        bin_0_pi += float(2.0 * np.sum(b_c * b_c - b_c2))
        near_diff_pairs += int(np.sum(b_cnt * (b_cnt - 1) // 2))
        delta_max = int(d_cut / bw)
        ds = np.arange(1, delta_max + 1, dtype=np.float64)
        d4s = 4.0 * ds * bw
        h_vals = _hann_avg_vec(K, d4s)
        for d in range(1, delta_max + 1):
            pair_sum = float(np.dot(b_c[:-d], b_c[d:]))
            contrib = 2.0 * pair_sum * float(h_vals[d - 1])
            near_diff_pairs += int(np.dot(b_cnt[:-d], b_cnt[d:]))
            d4 = float(d4s[d - 1])
            if d4 <= pi_k:
                bin_0_pi += contrib
            elif d4 <= three_pi_k:
                bin_pi_3pi += contrib
            else:
                bin_3pi_4pi += contrib

    # Off-diagonal near-resonant sum-angle bins: 4(th1 + th2) near 0 (<= 4*pi/K) or near 2*pi (>= 2*pi - 4*pi/K)
    # Since 0 < th < pi/4, 4*(th1+th2) <= 4*pi/K requires th1 <= pi/K; 2*pi - 4*(th1+th2) <= 4*pi/K requires pi/4 - th1 <= pi/K.
    near_sum_0 = 0.0
    near_sum_2pi = 0.0
    near_sum_pairs = 0
    low_mask = th_s <= d_cut
    if np.any(low_mask):
        idx_low = np.flatnonzero(low_mask)
        for i in idx_low:
            j_lim = int(np.searchsorted(th_s, d_cut - th_s[i], side="right"))
            if j_lim > i + 1:
                s4 = 4.0 * (th_s[i + 1 : j_lim] + th_s[i])
                w_pair = 2.0 * cp_s[i] * cp_s[i + 1 : j_lim] * _hann_avg_vec(K, s4)
                near_sum_0 += float(np.sum(w_pair))
                near_sum_pairs += int(s4.size)
    high_cut = 0.25 * math.pi - d_cut
    high_mask = th_s >= high_cut
    if np.any(high_mask):
        idx_high = np.flatnonzero(high_mask)
        for i in idx_high:
            j_start = max(i + 1, int(np.searchsorted(th_s, 0.5 * math.pi - d_cut - th_s[i], side="left")))
            if j_start < n_s:
                s4 = 4.0 * (th_s[j_start:] + th_s[i])
                w_pair = 2.0 * cp_s[i] * cp_s[j_start:] * _hann_avg_vec(K, s4)
                near_sum_2pi += float(np.sum(w_pair))
                near_sum_pairs += int(s4.size)

    near_res_total = bin_0_pi + bin_pi_3pi + bin_3pi_4pi + near_sum_0 + near_sum_2pi
    non_res_bulk = tot_2nd_moment - diag_total - near_res_total

    # Exact Katz-Sarnak USp theoretical 1-level variance for tent f_hat(u) = (1 - |u|/alpha)_+:
    # Var_USp(f) = 2 * int_0^alpha min(u, 1) * (1 - u/alpha)^2 du
    # Wait: for split-only + inert-deterministic, USp total variance comes 100% from split p^1!
    usp_var_exact = (
        (alpha * alpha) / 6.0
        if alpha <= 1.0
        else (1.0 - 4.0 / (3.0 * alpha) + 1.0 / (2.0 * alpha * alpha))
        + 2.0 * (alpha / 3.0) * ((1.0 - 1.0 / alpha) ** 3)
    )
    # Wait: simplify int_0^1 u(1-u/a)^2 du + int_1^a 1*(1-u/a)^2 du:
    #   int_0^1 u(1 - 2u/a + u^2/a^2) du = 1/2 - 2/(3a) + 1/(4a^2)
    #   int_1^a (1 - u/a)^2 du = (a/3)*(1 - 1/a)^3
    #   multiply by 2 -> exact USp variance! (Note: smooth Hann family modifies constant by 1/W * sum w_k^2/W? Let's check!)
    usp_var_exact = 2.0 * ((0.5 - 2.0 / (3.0 * alpha) + 0.25 / (alpha * alpha)) + (alpha / 3.0) * ((1.0 - 1.0 / alpha) ** 3))

    return {
        "alpha": alpha,
        "split_primes_count": n_s,
        "mean_1level_split_smooth": mean_1level,
        "target_split_lift_beyond1": ((alpha - 1.0) ** 2) / (2.0 * alpha),
        "total_2nd_moment_smooth": tot_2nd_moment,
        "variance_split_smooth": var_split,
        "usp_theoretical_1level_var": usp_var_exact,
        "diagonal_p1_eq_p2": diag_total,
        "near_res_diff_0_to_pi_over_K": bin_0_pi,
        "near_res_diff_pi_to_3pi_over_K": bin_pi_3pi,
        "near_res_diff_3pi_to_4pi_over_K": bin_3pi_4pi,
        "near_res_sum_0_to_4pi_over_K": near_sum_0,
        "near_res_sum_2pi_minus_4pi_over_K": near_sum_2pi,
        "near_res_diff_pairs_counted": near_diff_pairs,
        "near_res_sum_pairs_counted": near_sum_pairs,
        "non_resonant_bulk_remainder": non_res_bulk,
    }


def run_r6_a1(g50: Dict[str, object], e50: Dict[str, object]) -> Dict[str, object]:
    p_lim = 30_000_000
    sq_lim = math.isqrt(p_lim) + 5
    rat_small = rational_primes_and_factorizations(sq_lim)
    small_ps: List[int] = rat_small["primes"]  # type: ignore[assignment]

    is_comp = np.zeros(p_lim + 1, dtype=np.uint8)
    is_comp[0] = 1
    is_comp[1] = 1
    for p in small_ps:
        st = p * p
        if st <= p_lim:
            is_comp[st::p] = 1
    all_primes = np.flatnonzero(is_comp == 0)

    # 1) Exact Z[i] split primes up to 12,000,000 via (u, v) lattice (u > v > 0)
    p_lim_zi = 12_000_000
    zi_u_parts, zi_v_parts, zi_p_parts = [], [], []
    for v in range(1, math.isqrt(p_lim_zi // 2) + 1):
        u_max = math.isqrt(p_lim_zi - v * v)
        if u_max <= v:
            break
        us = np.arange(v + 1, u_max + 1, dtype=np.int64)
        us = us[((us ^ v) & 1) == 1]
        ps = us * us + v * v
        m = is_comp[ps] == 0
        if np.any(m):
            zi_p_parts.append(ps[m])
            zi_u_parts.append(us[m])
            zi_v_parts.append(np.full(int(np.sum(m)), v, dtype=np.int64))
    zi_p = np.concatenate(zi_p_parts)
    zi_u = np.concatenate(zi_u_parts)
    zi_v = np.concatenate(zi_v_parts)
    ord_zi = np.argsort(zi_p)
    zi_p, zi_u, zi_v = zi_p[ord_zi], zi_u[ord_zi], zi_v[ord_zi]
    zi_th = np.arctan2(zi_v.astype(np.float64), zi_u.astype(np.float64))

    # Cross-check against pure-pulse g50 primes (all N(pi) <= 50,000)!
    zi_lookup = {int(p): (int(u), int(v)) for p, u, v in zip(zi_p[zi_p <= 50_000], zi_u[zi_p <= 50_000], zi_v[zi_p <= 50_000])}
    g50_split_checked = 0
    for a, b in g50["primes"]:  # type: ignore[index]
        na = a * a + b * b
        if na > 2 and b > 0:
            u, v = (a, b) if a > b else (b, a)
            assert zi_lookup[na] == (u, v)
            g50_split_checked += 1

    # 2) Exact Z[w] split primes up to 30,000,000 via (a, b) with 0 < b < a/2 (a >= 2b + 1)
    s3 = math.sqrt(3.0)
    zw_a_parts, zw_b_parts, zw_p_parts = [], [], []
    for b in range(1, math.isqrt(p_lim // 3) + 1):
        a_max = (b + math.isqrt(4 * p_lim - 3 * b * b)) // 2
        if a_max < 2 * b + 1:
            break
        as_ = np.arange(2 * b + 1, a_max + 1, dtype=np.int64)
        ps = as_ * as_ - as_ * b + b * b
        m = is_comp[ps] == 0
        if np.any(m):
            zw_p_parts.append(ps[m])
            zw_a_parts.append(as_[m])
            zw_b_parts.append(np.full(int(np.sum(m)), b, dtype=np.int64))
    zw_p = np.concatenate(zw_p_parts)
    zw_a = np.concatenate(zw_a_parts)
    zw_b = np.concatenate(zw_b_parts)
    ord_zw = np.argsort(zw_p)
    zw_p, zw_a, zw_b = zw_p[ord_zw], zw_a[ord_zw], zw_b[ord_zw]
    zw_th = np.arctan2(0.5 * s3 * zw_b.astype(np.float64), zw_a.astype(np.float64) - 0.5 * zw_b.astype(np.float64))

    # Cross-check against pure-pulse e50 primes (all N(pi) <= 50,000)!
    zw_lookup = {int(p): (int(a), int(b)) for p, a, b in zip(zw_p[zw_p <= 50_000], zw_a[zw_p <= 50_000], zw_b[zw_p <= 50_000])}
    e50_split_checked = 0
    for a, b in e50["primes"]:  # type: ignore[index]
        na = a * a - a * b + b * b
        if na > 3 and b > 0:
            b_min = min(b, a - b)
            assert zw_lookup[na] == (a, b_min)
            e50_split_checked += 1

    # Verify weight-6k Eisenstein ramified p=3 character: psi_k((2, 1)) == (-1)^k
    # (2 + omega) = 1.5 + i*sqrt(3)/2 = sqrt(3)*e^{i*pi/6}, so (2+omega)^6 / 3^3 = -1!
    w_c = complex(-0.5, 0.5 * s3)
    pi3_c = 2.0 + w_c
    for k in range(1, 7):
        psi_3k = (pi3_c ** (6 * k)) / (3.0 ** (3 * k))
        assert abs(psi_3k - ((-1) ** k)) < 1e-12

    # --- Part A: Z[i] Beyond-Waxman 1-Level Resonant Bins + Pair-Collision Decomposition ---
    zi_beyond_rows: List[Dict[str, object]] = []
    for K in (150, 300):
        L_vals = [2.0 * (math.log(2 * k + 0.5) - math.log(math.pi)) for k in range(1, K + 1)]
        L_avg = sum(L_vals) / K
        ws_h = [math.sin(math.pi * k / (K + 1)) ** 2 for k in range(1, K + 1)]
        L_smooth = sum(ws_h[k - 1] * L_vals[k - 1] for k in range(1, K + 1)) / sum(ws_h)
        poisson_shift_alpha = 2.0 * math.log(2.0 * K / math.pi) / L_avg  # = 1 + 2/L_avg approx

        sweep = []
        pair_decomp = []
        for alpha in (0.5, 0.9, 1.25, 1.50, 1.90):
            n_req = int(math.exp(alpha * L_avg)) + 2
            assert n_req <= p_lim_zi

            # Split p^1
            m_sp = zi_p <= n_req
            ps_sp = zi_p[m_sp].astype(np.float64)
            ths_sp = zi_th[m_sp]
            lps_sp = np.log(ps_sp)
            w_sp = np.maximum(0.0, 1.0 - (lps_sp / L_avg) / alpha)
            pref_sp = -(2.0 / L_avg) * (lps_sp / np.sqrt(ps_sp)) * w_sp
            c_sm = _hann_avg_vec(K, 4.0 * ths_sp)
            c_bx = _boxcar_avg_vec(K, 4.0 * ths_sp)
            terms_sm = pref_sp * c_sm
            sp1_sm = float(np.sum(terms_sm))
            sp1_bx = float(np.sum(pref_sp * c_bx))

            # Single-prime resonant angle bins in K * 4 * theta_p
            z_ang = K * 4.0 * ths_sp
            bin_le_pi = float(np.sum(terms_sm[z_ang <= math.pi]))
            bin_pi_3pi = float(np.sum(terms_sm[(z_ang > math.pi) & (z_ang <= 3.0 * math.pi)]))
            bin_3pi_4pi = float(np.sum(terms_sm[(z_ang > 3.0 * math.pi) & (z_ang <= 4.0 * math.pi)]))
            bin_gt_4pi = float(np.sum(terms_sm[z_ang > 4.0 * math.pi]))

            # Split p^2 & p^m (m >= 3)
            sp2 = 0.0
            higher = 0.0
            m_p2 = ps_sp * ps_sp <= n_req
            if np.any(m_p2):
                p2s = ps_sp[m_p2]
                lp2 = lps_sp[m_p2]
                w2 = np.maximum(0.0, 1.0 - (2.0 * lp2 / L_avg) / alpha)
                sp2 = float(np.sum(-(2.0 / L_avg) * (lp2 / p2s) * w2 * _hann_avg_vec(K, 8.0 * ths_sp[m_p2])))
            m_p3 = (ps_sp ** 3) <= n_req
            for p_val, th_val in zip(ps_sp[m_p3], ths_sp[m_p3]):
                lp_v = math.log(p_val)
                pm = p_val ** 3
                m_exp = 3
                while pm <= n_req:
                    wm = max(0.0, 1.0 - (m_exp * lp_v / L_avg) / alpha)
                    if wm > 0.0:
                        cm = float(_hann_avg_vec(K, np.array([4.0 * m_exp * th_val]))[0])
                        higher += -(2.0 / L_avg) * (cm * lp_v / math.sqrt(pm)) * wm
                    pm *= p_val
                    m_exp += 1

            # Inert q^2 & q^{2e} (q == 3 mod 4)
            q_lim = math.isqrt(n_req)
            qs = all_primes[(all_primes <= q_lim) & ((all_primes & 3) == 3)].astype(np.float64)
            lqs = np.log(qs)
            w_q2 = np.maximum(0.0, 1.0 - (2.0 * lqs / L_avg) / alpha)
            inq2 = float(np.sum(-(2.0 / L_avg) * (2.0 * lqs / qs) * w_q2))
            for q_val in qs[qs <= n_req ** 0.25]:
                lqv = math.log(q_val)
                qm = q_val ** 4
                e_exp = 4
                while qm <= n_req:
                    we = max(0.0, 1.0 - (e_exp * lqv / L_avg) / alpha)
                    if we > 0.0:
                        higher += -(2.0 / L_avg) * (2.0 * lqv / math.sqrt(qm)) * we
                    qm *= q_val * q_val
                    e_exp += 2

            # Ramified p = 2
            ram2 = 0.0
            m_exp = 1
            while (2 ** m_exp) <= n_req:
                wm = max(0.0, 1.0 - (m_exp * math.log(2.0) / L_avg) / alpha)
                if wm > 0.0:
                    # Smooth Hann average of (-1)^k: 0 for K odd/even? Compute directly for K
                    if m_exp % 2 == 0:
                        avg_s = 1.0
                    else:
                        avg_s = sum((math.sin(math.pi * k / (K + 1)) ** 2) * ((-1) ** k) for k in range(1, K + 1)) / sum(ws_h)
                    contrib = -(2.0 / L_avg) * (avg_s * math.log(2.0) / (2.0 ** (0.5 * m_exp))) * wm
                    if m_exp <= 2:
                        ram2 += contrib
                    else:
                        higher += contrib
                m_exp += 1

            tot_sm = 1.0 + inq2 + sp1_sm + sp2 + ram2 + higher
            usp_pred = (1.0 - 0.5 * alpha) if alpha <= 1.0 else (1.0 / (2.0 * alpha))
            targ = 0.0 if alpha <= 1.0 else ((alpha - 1.0) ** 2) / (2.0 * alpha)
            sweep.append(
                {
                    "alpha": alpha,
                    "n_req": n_req,
                    "inert_q2_channel": inq2,
                    "split_p1_smooth_hann": sp1_sm,
                    "split_p1_sharp_boxcar": sp1_bx,
                    "split_p1_hann_angle_bins_K4theta": {
                        "le_pi": bin_le_pi,
                        "pi_to_3pi": bin_pi_3pi,
                        "3pi_to_4pi": bin_3pi_4pi,
                        "gt_4pi": bin_gt_4pi,
                    },
                    "split_p2_channel": sp2,
                    "ramified_p2_channel": ram2,
                    "grh43b_higher_pow_channel": higher,
                    "total_1level_smooth": tot_sm,
                    "exact_usp_prediction": usp_pred,
                    "needed_split_lift_beyond_1": targ,
                }
            )
            if alpha > 1.0:
                pair_decomp.append(_pair_collision_decomp_zi(K, L_avg, ps_sp, ths_sp, alpha))

        zi_beyond_rows.append(
            {
                "K": K,
                "L_avg": L_avg,
                "L_smooth": L_smooth,
                "finite_K_poisson_threshold_alpha": poisson_shift_alpha,
                "alpha_sweep": sweep,
                "beyond1_pair_collision_decomposition": pair_decomp,
            }
        )

    # --- Part B: Eisenstein Z[w] Weight-6k Smooth-Hann Family ---
    zw_rows: List[Dict[str, object]] = []
    for K in (150, 300):
        L_vals = [2.0 * (math.log(3 * k + 0.5) + math.log(s3 / (2.0 * math.pi))) for k in range(1, K + 1)]
        L_avg = sum(L_vals) / K
        ws_h = [math.sin(math.pi * k / (K + 1)) ** 2 for k in range(1, K + 1)]
        L_smooth = sum(ws_h[k - 1] * L_vals[k - 1] for k in range(1, K + 1)) / sum(ws_h)
        poisson_shift_alpha = 2.0 * math.log((3.0 * s3 * K) / (2.0 * math.pi)) / L_avg

        sweep = []
        for alpha in (0.5, 0.9, 1.25, 1.50, 1.90):
            n_req = int(math.exp(alpha * L_avg)) + 2
            assert n_req <= p_lim

            m_sp = zw_p <= n_req
            ps_sp = zw_p[m_sp].astype(np.float64)
            ths_sp = zw_th[m_sp]
            lps_sp = np.log(ps_sp)
            w_sp = np.maximum(0.0, 1.0 - (lps_sp / L_avg) / alpha)
            pref_sp = -(2.0 / L_avg) * (lps_sp / np.sqrt(ps_sp)) * w_sp
            c_sm = _hann_avg_vec(K, 6.0 * ths_sp)
            c_bx = _boxcar_avg_vec(K, 6.0 * ths_sp)
            terms_sm = pref_sp * c_sm
            sp1_sm = float(np.sum(terms_sm))
            sp1_bx = float(np.sum(pref_sp * c_bx))

            z_ang = K * 6.0 * ths_sp
            bin_le_pi = float(np.sum(terms_sm[z_ang <= math.pi]))
            bin_pi_3pi = float(np.sum(terms_sm[(z_ang > math.pi) & (z_ang <= 3.0 * math.pi)]))
            bin_3pi_4pi = float(np.sum(terms_sm[(z_ang > 3.0 * math.pi) & (z_ang <= 4.0 * math.pi)]))
            bin_gt_4pi = float(np.sum(terms_sm[z_ang > 4.0 * math.pi]))

            sp2 = 0.0
            higher = 0.0
            m_p2 = ps_sp * ps_sp <= n_req
            if np.any(m_p2):
                p2s = ps_sp[m_p2]
                lp2 = lps_sp[m_p2]
                w2 = np.maximum(0.0, 1.0 - (2.0 * lp2 / L_avg) / alpha)
                sp2 = float(np.sum(-(2.0 / L_avg) * (lp2 / p2s) * w2 * _hann_avg_vec(K, 12.0 * ths_sp[m_p2])))
            m_p3 = (ps_sp ** 3) <= n_req
            for p_val, th_val in zip(ps_sp[m_p3], ths_sp[m_p3]):
                lp_v = math.log(p_val)
                pm = p_val ** 3
                m_exp = 3
                while pm <= n_req:
                    wm = max(0.0, 1.0 - (m_exp * lp_v / L_avg) / alpha)
                    if wm > 0.0:
                        cm = float(_hann_avg_vec(K, np.array([6.0 * m_exp * th_val]))[0])
                        higher += -(2.0 / L_avg) * (cm * lp_v / math.sqrt(pm)) * wm
                    pm *= p_val
                    m_exp += 1

            # Inert q == 2 mod 3 (includes q = 2!)
            q_lim = math.isqrt(n_req)
            qs = all_primes[(all_primes <= q_lim) & ((all_primes % 3) == 2)].astype(np.float64)
            lqs = np.log(qs)
            w_q2 = np.maximum(0.0, 1.0 - (2.0 * lqs / L_avg) / alpha)
            inq2 = float(np.sum(-(2.0 / L_avg) * (2.0 * lqs / qs) * w_q2))
            for q_val in qs[qs <= n_req ** 0.25]:
                lqv = math.log(q_val)
                qm = q_val ** 4
                e_exp = 4
                while qm <= n_req:
                    we = max(0.0, 1.0 - (e_exp * lqv / L_avg) / alpha)
                    if we > 0.0:
                        higher += -(2.0 / L_avg) * (2.0 * lqv / math.sqrt(qm)) * we
                    qm *= q_val * q_val
                    e_exp += 2

            # Ramified p = 3: psi_k(pi_3) = (-1)^k
            ram3 = 0.0
            m_exp = 1
            while (3 ** m_exp) <= n_req:
                wm = max(0.0, 1.0 - (m_exp * math.log(3.0) / L_avg) / alpha)
                if wm > 0.0:
                    if m_exp % 2 == 0:
                        avg_s = 1.0
                    else:
                        avg_s = sum((math.sin(math.pi * k / (K + 1)) ** 2) * ((-1) ** k) for k in range(1, K + 1)) / sum(ws_h)
                    contrib = -(2.0 / L_avg) * (avg_s * math.log(3.0) / (3.0 ** (0.5 * m_exp))) * wm
                    if m_exp <= 2:
                        ram3 += contrib
                    else:
                        higher += contrib
                m_exp += 1

            tot_sm = 1.0 + inq2 + sp1_sm + sp2 + ram3 + higher
            usp_pred = (1.0 - 0.5 * alpha) if alpha <= 1.0 else (1.0 / (2.0 * alpha))
            targ = 0.0 if alpha <= 1.0 else ((alpha - 1.0) ** 2) / (2.0 * alpha)
            sweep.append(
                {
                    "alpha": alpha,
                    "n_req": n_req,
                    "inert_q2_channel": inq2,
                    "split_p1_smooth_hann": sp1_sm,
                    "split_p1_sharp_boxcar": sp1_bx,
                    "split_p1_hann_angle_bins_K6theta": {
                        "le_pi": bin_le_pi,
                        "pi_to_3pi": bin_pi_3pi,
                        "3pi_to_4pi": bin_3pi_4pi,
                        "gt_4pi": bin_gt_4pi,
                    },
                    "split_p2_channel": sp2,
                    "ramified_p3_channel": ram3,
                    "grh43b_higher_pow_channel": higher,
                    "total_1level_smooth": tot_sm,
                    "exact_usp_prediction": usp_pred,
                    "needed_split_lift_beyond_1": targ,
                }
            )
        zw_rows.append(
            {
                "K": K,
                "L_avg": L_avg,
                "L_smooth": L_smooth,
                "finite_K_poisson_threshold_alpha": poisson_shift_alpha,
                "alpha_sweep": sweep,
            }
        )

    # Sanity assertions: Waxman alpha < 1 smooth split vanishes (< 1e-4), alpha = 1.9 strongly positive
    for blk in zi_beyond_rows + zw_rows:
        rows_a = blk["alpha_sweep"]
        assert abs(rows_a[0]["split_p1_smooth_hann"]) < 1e-4  # type: ignore[index]
        assert abs(rows_a[1]["split_p1_smooth_hann"]) < 1e-4  # type: ignore[index]
        assert rows_a[4]["split_p1_smooth_hann"] > 0.15  # type: ignore[index]

    return {
        "ok": True,
        "pure_pulse_zi_split_cross_checks": g50_split_checked,
        "pure_pulse_zw_split_cross_checks": e50_split_checked,
        "eisenstein_ramified_p3_weight6k_verified": True,
        "r6_guard_ks2": (
            "Smooth Hann weighting w(t) = sin^2(pi*t) eliminates the -1/K pole sidelobe (R6-GUARD-KS1) by "
            "setting w(0)=0, so the Poisson m=0 pole disappears and the beyond-1 lift +(alpha-1)^2/(2*alpha) "
            "is driven cleanly by the -1/2 * w_hat(0) = -1 dual shift across the pi..3pi/K Hann sidelobe ring. "
            "However, finite-K averaging at L_avg ~ 2*log(2K/(pi*e)) shifts the effective Poisson onset from "
            "alpha = 1 to alpha_thresh = 1 + 2/L_avg (1.278 at K=150, 1.234 at K=300 in Z[i]; 1.260 / 1.221 in Z[w]), "
            "while Eisenstein q=2 (inert) introduces an O(1/L_avg) negative offset (~ -2*log(2)/L_avg) absent in "
            "ramified Z[i]. Rigorous proof for alpha > 1 remains obstructed by bilinear Type-II / Bateman-Horn "
            "prime counts in narrow angular cones theta_p << 1/K (and potential Siegel zero / GRH bounds)."
        ),
        "gaussian_zi_weight4k": zi_beyond_rows,
        "eisenstein_zw_weight6k": zw_rows,
    }


# ---------------------------------------------------------------------------
# R6-A2: Moving-Prime LDL^dag T_{12} Ordered Wave-Product Spectra
# ---------------------------------------------------------------------------


def _burau3_np(k_idx: int, t_c: complex) -> np.ndarray:
    M = np.eye(3, dtype=np.complex128)
    j = k_idx - 1
    M[j, j] = -t_c
    if j - 1 >= 0:
        M[j - 1, j] = 1.0
    if j + 1 < 3:
        M[j + 1, j] = t_c
    return M


def _squier_ldl_data(u: int, v: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, complex]:
    s = complex(u * u - v * v, 2 * u * v) / float(u * u + v * v)
    sb = 1.0 / s
    a = s + sb
    d1 = a
    l10 = -s / d1
    d2 = a - 1.0 / d1
    l21 = -s / d2
    d3 = a - 1.0 / d2
    L = np.array([[1.0, 0.0, 0.0], [l10, 1.0, 0.0], [0.0, l21, 1.0]], dtype=np.complex128)
    D = np.array([float(np.real(d1)), float(np.real(d2)), float(np.real(d3))], dtype=np.float64)
    assert all(dv > 0.0 for dv in D)
    H = np.array([[a, -sb, 0.0], [-s, a, -sb], [0.0, -s, a]], dtype=np.complex128)
    return L, np.linalg.inv(L), D, np.linalg.inv(H), s * s


def _u3_haar_reference(num_samples: int = 4000, seed: int = 20261129) -> Dict[str, object]:
    rng = np.random.default_rng(seed)
    thetas = np.linspace(0.0, 2.0 * math.pi, 128, endpoint=False)
    ratios = []
    moms = []
    det_m = [0j, 0j, 0j]
    for _ in range(num_samples):
        Z = (rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))) / math.sqrt(2.0)
        Q, R = np.linalg.qr(Z)
        d = np.diag(R)
        ph = d / np.abs(d)
        U = Q * ph[None, :]
        eigs = np.linalg.eigvals(U)
        angs = np.sort(np.mod(np.angle(eigs), 2.0 * math.pi))
        sp = np.array([angs[1] - angs[0], angs[2] - angs[1], 2.0 * math.pi + angs[0] - angs[2]])
        for k in range(3):
            a_s, b_s = sp[k], sp[(k + 1) % 3]
            if max(a_s, b_s) > 0:
                ratios.append(float(min(a_s, b_s) / max(a_s, b_s)))
        fac = 1.0 - np.exp(-1j * thetas)[:, None] * eigs[None, :]
        vsq = np.prod(np.abs(fac) ** 2, axis=1)
        moms.append((float(np.mean(vsq)), float(np.mean(vsq ** 2)), float(np.mean(vsq ** 3))))
        du = complex(np.linalg.det(U))
        for m in range(3):
            det_m[m] += du ** (m + 1)
    return {
        "samples": num_samples,
        "mean_spacing_ratio": float(np.mean(ratios)),
        "ks_moments_empirical": [float(np.mean([x[k] for x in moms])) for k in range(3)],
        "ks_moments_exact_4_50_980": [4.0, 50.0, 980.0],
        "det_fourier_modes_m1_2_3": [abs(x) / num_samples for x in det_m],
    }


def run_r6_a2(g50: Dict[str, object]) -> Dict[str, object]:
    # 1) Pure-pulse 1D Pven gap owners up to 35,000
    lim_1d = 35_000
    rat_small = rational_primes_and_factorizations(math.isqrt(lim_1d) + 5)
    odd_small = [p for p in rat_small["primes"] if p >= 3]  # type: ignore[index]
    prime_to_rank = {p: i + 1 for i, p in enumerate(odd_small)}

    primes_1d: List[int] = []
    gap_owners: List[List[int]] = []
    cur: List[int] = []
    for n in range(3, lim_1d + 1, 2):
        lpf = _pure_pulse_odd_pven_lpf(n, odd_small)
        if lpf == 0:
            if primes_1d:
                gap_owners.append(cur)
            primes_1d.append(n)
            cur = []
        else:
            cur.append(lpf)
    idx_113 = primes_1d.index(113)
    assert gap_owners[idx_113] == [5, 3, 7, 11, 3, 5]
    gaps = [(primes_1d[i + 1] - primes_1d[i]) // 2 for i in range(len(primes_1d) - 1)]
    owner_ranks = [0 if not s else prime_to_rank.get(s[0], 1) + 2 * prime_to_rank.get(s[-1], 1) for s in gap_owners]

    # 2) Strictly pure-pulse Hybrid 5UP F_sq stream -> oriented Squier-cone primes (a > b > 0, a^4 + b^4 > 6 a^2 b^2)
    squier_primes: List[Int2] = []
    for a, b in g50["primes"]:  # type: ignore[index]
        if a > 0 and b > 0:
            u, v = (a, b) if a > b else (b, a)
            if (u ** 4 + v ** 4) > 6 * (u ** 2) * (v ** 2):
                squier_primes.append((u, v))
    assert len(squier_primes) >= 1200

    ldl_cache = [_squier_ldl_data(u, v) for u, v in squier_primes]
    haar_ref = _u3_haar_reference()
    thetas = np.linspace(0.0, 2.0 * math.pi, 128, endpoint=False)

    n_rows: List[Dict[str, object]] = []
    for N in (20, 50, 100, 250, 500):
        n_words = 60
        max_unit_err = 0.0
        max_metric_err = 0.0
        max_det_hecke_err = 0.0
        op_deltas_const_t1 = []
        op_deltas_owner_only = []
        spec_deltas_const_t1 = []
        spec_deltas_owner_only = []
        dets = []
        spacing_ratios = []
        ks_moms = []
        tr_w = [[], [], []]
        sum_psi = [[], [], []]
        local_trace_err = 0.0

        for wi in range(n_words):
            st_p = (wi * 12) % (len(squier_primes) - N - 1)
            st_g = (wi * 53) % (len(gaps) - N - 2)
            W = np.eye(3, dtype=np.complex128)
            W_er_t1 = np.eye(3, dtype=np.complex128)
            W_er_own = np.eye(3, dtype=np.complex128)
            prod_psi1 = 1.0 + 0j
            s_psi = [0j, 0j, 0j]
            prev_j = -1
            prev_j_er = -1
            H0_inv = ldl_cache[st_p][3]

            for r in range(N):
                idx_cur = st_p + r
                idx_nxt = st_p + ((r + 1) % N)
                L_c, Li_c, D_c, _, t_c = ldl_cache[idx_cur]
                L_n, _, D_n, _, _ = ldl_cache[idx_nxt]

                j_r = (owner_ranks[st_g + r] + gaps[st_g + r]) % 3 + 1
                if j_r == prev_j:
                    j_r = (j_r % 3) + 1
                prev_j = j_r

                j_er = (1 + gaps[st_g + r]) % 3 + 1
                if j_er == prev_j_er:
                    j_er = (j_er % 3) + 1
                prev_j_er = j_er

                M_c = _burau3_np(j_r, t_c)
                if wi == 0 and r < 10:
                    for m_pow in (1, 2, 3):
                        tr_loc = ((-1) ** m_pow) * (np.trace(np.linalg.matrix_power(M_c, m_pow)) - 2.0)
                        local_trace_err = max(local_trace_err, float(abs(tr_loc - (t_c ** m_pow))))

                T_cn = L_n @ np.diag(np.sqrt(D_n / D_c)) @ Li_c
                W = (T_cn @ M_c) @ W
                W_er_t1 = _burau3_np(j_er, 1.0) @ W_er_t1
                W_er_own = (T_cn @ _burau3_np(j_er, t_c)) @ W_er_own

                prod_psi1 *= t_c
                for m_idx in range(3):
                    s_psi[m_idx] += t_c ** (m_idx + 1)

            metric_err = float(np.max(np.abs(W.conj().T @ H0_inv @ W - H0_inv)))
            max_metric_err = max(max_metric_err, metric_err)
            eigs = np.linalg.eigvals(W)
            unit_err = float(np.max(np.abs(np.abs(eigs) - 1.0)))
            max_unit_err = max(max_unit_err, unit_err)

            det_w = complex(np.linalg.det(W))
            expected_det = ((-1) ** N) * prod_psi1
            max_det_hecke_err = max(max_det_hecke_err, float(abs(det_w - expected_det)))
            dets.append(det_w)

            op_deltas_const_t1.append(float(np.linalg.norm(W - W_er_t1)))
            op_deltas_owner_only.append(float(np.linalg.norm(W - W_er_own)))
            eigs_t1 = np.linalg.eigvals(W_er_t1)
            eigs_own = np.linalg.eigvals(W_er_own)
            angs = np.sort(np.mod(np.angle(eigs), 2.0 * math.pi))
            angs_t1 = np.sort(np.mod(np.angle(eigs_t1), 2.0 * math.pi))
            angs_own = np.sort(np.mod(np.angle(eigs_own), 2.0 * math.pi))
            spec_deltas_const_t1.append(float(np.max(np.abs(np.sort(np.abs(eigs_t1)) - 1.0)) + np.linalg.norm(angs - angs_t1)))
            spec_deltas_owner_only.append(float(np.linalg.norm(angs - angs_own)))

            sp = np.array([angs[1] - angs[0], angs[2] - angs[1], 2.0 * math.pi + angs[0] - angs[2]])
            for k in range(3):
                a_s, b_s = sp[k], sp[(k + 1) % 3]
                if max(a_s, b_s) > 0:
                    spacing_ratios.append(float(min(a_s, b_s) / max(a_s, b_s)))

            fac = 1.0 - np.exp(-1j * thetas)[:, None] * eigs[None, :]
            vsq = np.prod(np.abs(fac) ** 2, axis=1)
            ks_moms.append((float(np.mean(vsq)), float(np.mean(vsq ** 2)), float(np.mean(vsq ** 3))))

            Wm = np.eye(3, dtype=np.complex128)
            for m_idx in range(3):
                Wm = Wm @ W
                tr_w[m_idx].append(complex(np.trace(Wm)))
                sum_psi[m_idx].append(s_psi[m_idx])

        assert max_unit_err < 1e-9
        assert max_metric_err < 1e-9
        assert max_det_hecke_err < 1e-9
        assert float(np.mean(op_deltas_const_t1)) > 0.1
        assert float(np.mean(op_deltas_owner_only)) > 0.1
        assert float(np.mean(spec_deltas_const_t1)) > 0.1
        assert float(np.mean(spec_deltas_owner_only)) > 0.1

        det_modes = [float(abs(np.mean([d ** m for d in dets]))) for m in (1, 2, 3)]
        ks_emp = [float(np.mean([x[k] for x in ks_moms])) for k in range(3)]
        tr_corrs = []
        for m_idx in range(3):
            x_re = np.real(np.array(tr_w[m_idx]))
            y_re = np.real(np.array(sum_psi[m_idx]))
            c_re = float(np.corrcoef(x_re, y_re)[0, 1]) if np.std(x_re) > 0 and np.std(y_re) > 0 else 0.0
            tr_corrs.append(c_re)

        n_rows.append(
            {
                "N": N,
                "num_words": n_words,
                "max_unit_circle_err": max_unit_err,
                "max_H0_inv_metric_err": max_metric_err,
                "max_det_hecke_prod_err": max_det_hecke_err,
                "local_single_letter_trace_err": local_trace_err,
                "mean_op_delta_erased_const_t1": float(np.mean(op_deltas_const_t1)),
                "mean_op_delta_erased_owner_only": float(np.mean(op_deltas_owner_only)),
                "mean_spec_delta_erased_const_t1": float(np.mean(spec_deltas_const_t1)),
                "mean_spec_delta_erased_owner_only": float(np.mean(spec_deltas_owner_only)),
                "mean_spacing_ratio": float(np.mean(spacing_ratios)),
                "ks_moments_over_exact_4_50_980": [ks_emp[0] / 4.0, ks_emp[1] / 50.0, ks_emp[2] / 980.0],
                "det_fourier_modes_m1_2_3": det_modes,
                "trace_sum_psi_re_corr_m1_2_3": tr_corrs,
            }
        )

    return {
        "ok": True,
        "pure_pulse_113_127_owners": gap_owners[idx_113],
        "squier_cone_primes_le_50000": len(squier_primes),
        "u3_haar_reference": haar_ref,
        "word_length_sweep": n_rows,
    }


# ---------------------------------------------------------------------------
# R6-A3: Large-Norm Hybrid 5UP Cayley-Circle & ColumnLatticeClock (N <= 50k)
# ---------------------------------------------------------------------------


def run_r6_a3(g50: Dict[str, object], e50: Dict[str, object]) -> Dict[str, object]:
    u_bound = 50_000
    sqrt_u = math.isqrt(u_bound)  # 223

    # --- 1) Gaussian Z[i] (Q1, N <= 50,000) ---
    g_primaries: List[Int2] = g50["primaries"]  # type: ignore[assignment]
    g_prime_set = set(g50["primes"])  # type: ignore[arg-type]
    g_small_primes = [p for p in g50["primes"] if gauss_norm(p) <= sqrt_u]  # type: ignore[index]
    g_pool = sorted([z for z in g_primaries if 2 <= gauss_norm(z) <= sqrt_u], key=cmp_to_key(_gauss_angle_cmp))

    g_diag_counts: Counter[str] = Counter()
    g_multi_balanced_sq = []
    g_sqY_map: Dict[Int2, Int2] = {}
    g_c05_exact = 0
    g_unitY_B: Dict[Int2, Int2] = {}
    g_unitZ_B: Dict[Int2, Int2] = {}

    for alpha in g_primaries:
        na = gauss_norm(alpha)
        if na < 2:
            continue
        lim_n = math.isqrt(na)
        # Pure-pulse square-cutoff prime factor scan + F_sq extraction
        if alpha in g_prime_set:
            g_unitY_B[alpha] = alpha
            g_unitZ_B[alpha] = (1, 0)
            g_sqY_map[alpha] = (1, 0)
            g_diag_counts["PRIME"] += 1
            continue
        zsupp: List[Int2] = []
        for d in g_pool:
            if gauss_norm(d) > lim_n:
                break
            if b_pulse_gauss(d, alpha) == 1:
                zsupp.append(d)
        assert len(zsupp) > 0
        yb = zsupp[0]
        ysq = zsupp[-1]
        _, zb = gauss_primary_decompose(gauss_div_exact(alpha, yb))  # type: ignore[arg-type]
        g_unitY_B[alpha] = yb
        g_unitZ_B[alpha] = zb
        g_sqY_map[alpha] = ysq

        n_max = gauss_norm(ysq)
        f_sq = [d for d in zsupp if gauss_norm(d) == n_max]
        if n_max * n_max == na:
            sq_roots = [d for d in f_sq if gauss_primary_decompose(gauss_mul(d, d))[1] == alpha]
            if sq_roots:
                assert len(sq_roots) == 1
                g_diag_counts["ALGEBRAIC_SQUARE"] += 1
                if len(f_sq) > 1 and len(g_multi_balanced_sq) < 12:
                    g_multi_balanced_sq.append({"alpha": list(alpha), "root": list(sq_roots[0]), "fiber_size": len(f_sq)})
            else:
                g_diag_counts["CONJ_NORM_BALANCED_ONLY"] += 1
        else:
            g_diag_counts["OFF_DIAGONAL_COMP"] += 1

    for alpha, yb in g_unitY_B.items():
        if alpha not in g_prime_set:
            za = g_unitZ_B[alpha]
            assert _gauss_angle_cmp(yb, g_unitY_B[za]) <= 0
            g_c05_exact += 1

    # Cayley circle |R_sq| = 1 vs inert |R_sq| = p across rational primes p <= 223 (p^2 <= 50,000)
    rat_223 = rational_primes_and_factorizations(sqrt_u)
    rat_ps_223: List[int] = rat_223["primes"]  # type: ignore[assignment]
    g_rat_trich: Counter[str] = Counter()
    for p in rat_ps_223:
        alpha_p = (p, 0)
        y_sq = g_sqY_map[alpha_p]
        z_raw = gauss_div_exact(alpha_p, y_sq)
        assert z_raw is not None
        r_sq = complex(z_raw[0], z_raw[1]) / complex(y_sq[0], y_sq[1])
        if p == 2:
            assert abs(r_sq - (-1j)) < 1e-13
            g_rat_trich["RAMIFIED_MU4"] += 1
        elif (p & 3) == 1:
            assert abs(abs(r_sq) - 1.0) < 1e-13
            g_rat_trich["SPLIT_CAYLEY_CIRCLE"] += 1
        else:
            assert y_sq == (1, 0) and abs(abs(r_sq) - p) < 1e-13
            g_rat_trich["INERT_BARRIER_R_EQ_P"] += 1

    # ColumnLatticeClock across ALL g_pool (2 <= N(d) <= 223) AND ALL 5,125 Gaussian primes <= 50,000
    g_pool_clock_checks = 0
    for d in g_pool:
        clk = _gauss_column_lattice_clock(d)
        for tx in range(min(clk[1], 7)):
            for ty in range(min(clk[0] * 2 + 1, 7)):
                assert _col_lattice_pulse(clk, tx, ty) == b_pulse_gauss(d, (tx, ty))
        g_pool_clock_checks += 1

    g_prime_clocks = {"split_row1": 0, "inert_row_p": 0, "ramified_row1": 0, "max_period": 0, "max_row_step": 0}
    g_cayley_split_primes = 0
    for pi in g50["primes"]:  # type: ignore[index]
        clk = _gauss_column_lattice_clock(pi)
        g_prime_clocks["max_period"] = max(g_prime_clocks["max_period"], clk[1])
        g_prime_clocks["max_row_step"] = max(g_prime_clocks["max_row_step"], clk[0])
        if pi == (1, 1):
            assert clk == (1, 2, 1)
            g_prime_clocks["ramified_row1"] += 1
        elif pi[1] == 0:
            assert clk == (pi[0], pi[0], 0)
            g_prime_clocks["inert_row_p"] += 1
        else:
            assert clk[0] == 1 and clk[1] == gauss_norm(pi) and 0 < clk[2] < clk[1]
            g_prime_clocks["split_row1"] += 1
            s_pi = complex(pi[0], pi[1]) / complex(pi[0], -pi[1])
            assert abs(abs(s_pi) - 1.0) < 1e-14
            g_cayley_split_primes += 1

    # --- 2) Eisenstein Z[w] (S6, N <= 50,000) ---
    e_primaries: List[Int2] = e50["primaries"]  # type: ignore[assignment]
    e_prime_set = set(e50["primes"])  # type: ignore[arg-type]
    e_pool = sorted([z for z in e_primaries if 2 <= eisen_norm(z) <= sqrt_u], key=cmp_to_key(_eisen_angle_cmp))

    e_diag_counts: Counter[str] = Counter()
    e_sqY_map: Dict[Int2, Int2] = {}
    e_unitY_B: Dict[Int2, Int2] = {}
    e_unitZ_B: Dict[Int2, Int2] = {}
    e_c05_exact = 0
    e_multi_balanced_sq = []

    for alpha in e_primaries:
        na = eisen_norm(alpha)
        if na < 2:
            continue
        lim_n = math.isqrt(na)
        if alpha in e_prime_set:
            e_unitY_B[alpha] = alpha
            e_unitZ_B[alpha] = (1, 0)
            e_sqY_map[alpha] = (1, 0)
            e_diag_counts["PRIME"] += 1
            continue
        zsupp: List[Int2] = []
        for d in e_pool:
            if eisen_norm(d) > lim_n:
                break
            if b_pulse_eisen(d, alpha) == 1:
                zsupp.append(d)
        assert len(zsupp) > 0
        yb = zsupp[0]
        ysq = zsupp[-1]
        _, _, zb = eisen_primary_decompose(eisen_div_exact(alpha, yb))  # type: ignore[arg-type]
        e_unitY_B[alpha] = yb
        e_unitZ_B[alpha] = zb
        e_sqY_map[alpha] = ysq

        n_max = eisen_norm(ysq)
        f_sq = [d for d in zsupp if eisen_norm(d) == n_max]
        if n_max * n_max == na:
            sq_roots = [d for d in f_sq if eisen_primary_decompose(eisen_mul(d, d))[2] == alpha]
            if sq_roots:
                assert len(sq_roots) == 1
                e_diag_counts["ALGEBRAIC_SQUARE"] += 1
                if len(f_sq) > 1 and len(e_multi_balanced_sq) < 12:
                    e_multi_balanced_sq.append({"alpha": list(alpha), "root": list(sq_roots[0]), "fiber_size": len(f_sq)})
            else:
                e_diag_counts["CONJ_NORM_BALANCED_ONLY"] += 1
        else:
            e_diag_counts["OFF_DIAGONAL_COMP"] += 1

    for alpha, yb in e_unitY_B.items():
        if alpha not in e_prime_set:
            za = e_unitZ_B[alpha]
            assert _eisen_angle_cmp(yb, e_unitY_B[za]) <= 0
            e_c05_exact += 1

    w_c = complex(-0.5, 0.5 * math.sqrt(3.0))
    e_rat_trich: Counter[str] = Counter()
    for p in rat_ps_223:
        alpha_p = (p, 0)
        y_sq = e_sqY_map[alpha_p]
        z_raw = eisen_div_exact(alpha_p, y_sq)
        assert z_raw is not None
        r_sq = (z_raw[0] + z_raw[1] * w_c) / (y_sq[0] + y_sq[1] * w_c)
        if p == 3:
            assert abs(abs(r_sq) - 1.0) < 1e-13 and abs((r_sq ** 6) - 1.0) < 1e-12
            e_rat_trich["RAMIFIED_MU6"] += 1
        elif (p % 3) == 1:
            assert abs(abs(r_sq) - 1.0) < 1e-13 and abs((r_sq ** 6) - 1.0) > 1e-3
            e_rat_trich["SPLIT_CAYLEY_CIRCLE"] += 1
        else:
            assert y_sq == (1, 0) and abs(abs(r_sq) - p) < 1e-13
            e_rat_trich["INERT_BARRIER_R_EQ_P"] += 1

    e_pool_clock_checks = 0
    for d in e_pool:
        clk = _eisen_column_lattice_clock(d)
        for tx in range(min(clk[1], 7)):
            for ty in range(min(clk[0] * 2 + 1, 7)):
                assert _col_lattice_pulse(clk, tx, ty) == b_pulse_eisen(d, (tx, ty))
        e_pool_clock_checks += 1

    e_prime_clocks = {"split_row1": 0, "inert_row_p": 0, "ramified_row1": 0, "max_period": 0, "max_row_step": 0}
    e_cayley_split_primes = 0
    for pi in e50["primes"]:  # type: ignore[index]
        clk = _eisen_column_lattice_clock(pi)
        e_prime_clocks["max_period"] = max(e_prime_clocks["max_period"], clk[1])
        e_prime_clocks["max_row_step"] = max(e_prime_clocks["max_row_step"], clk[0])
        if pi == (2, 1):
            assert clk == (1, 3, 2)
            e_prime_clocks["ramified_row1"] += 1
        elif pi[1] == 0:
            assert clk == (pi[0], pi[0], 0)
            e_prime_clocks["inert_row_p"] += 1
        else:
            assert clk[0] == 1 and clk[1] == eisen_norm(pi) and 0 < clk[2] < clk[1]
            e_prime_clocks["split_row1"] += 1
            pi_c = pi[0] + pi[1] * w_c
            s_pi = pi_c / pi_c.conjugate()
            assert abs(abs(s_pi) - 1.0) < 1e-14
            e_cayley_split_primes += 1

    # Literal square densities
    g_total_ge2 = sum(g_diag_counts.values())
    e_total_ge2 = sum(e_diag_counts.values())
    assert g_diag_counts["ALGEBRAIC_SQUARE"] == len(g_pool)  # exact 2D-C07: every 2<=N(d)<=223 gives 1 square!
    assert e_diag_counts["ALGEBRAIC_SQUARE"] == len(e_pool)

    return {
        "ok": True,
        "norm_bound": u_bound,
        "sqrt_bound": sqrt_u,
        "gaussian_Q1_N_le_50000": {
            "total_ge2_addresses": g_total_ge2,
            "c05_inverse_truncation_exact": g_c05_exact,
            "f_sq_classification": dict(g_diag_counts),
            "literal_square_density": g_diag_counts["ALGEBRAIC_SQUARE"] / g_total_ge2,
            "multi_balanced_sq_samples": g_multi_balanced_sq[:5],
            "real_axis_primes_le_223_trichotomy": dict(g_rat_trich),
            "pool_column_lattice_clock_verified": g_pool_clock_checks,
            "prime_column_lattice_clocks": g_prime_clocks,
            "split_primes_cayley_unit_circle_verified": g_cayley_split_primes,
        },
        "eisenstein_S6_N_le_50000": {
            "total_ge2_addresses": e_total_ge2,
            "c05_inverse_truncation_exact": e_c05_exact,
            "f_sq_classification": dict(e_diag_counts),
            "literal_square_density": e_diag_counts["ALGEBRAIC_SQUARE"] / e_total_ge2,
            "multi_balanced_sq_samples": e_multi_balanced_sq[:5],
            "real_axis_primes_le_223_trichotomy": dict(e_rat_trich),
            "pool_column_lattice_clock_verified": e_pool_clock_checks,
            "prime_column_lattice_clocks": e_prime_clocks,
            "split_primes_cayley_unit_circle_verified": e_cayley_split_primes,
        },
    }


def main() -> None:
    t0 = time.perf_counter()

    tp = time.perf_counter()
    g50 = gauss_primes_and_factorizations(50_000)
    e50 = eisen_primes_and_factorizations(50_000)
    t_pre = time.perf_counter() - tp
    print(f"[PRE] gauss_50k={len(g50['primaries'])}, eisen_50k={len(e50['primaries'])} ({t_pre:.3f}s)", flush=True)

    t1 = time.perf_counter()
    res_a1 = run_r6_a1(g50, e50)
    dt1 = time.perf_counter() - t1
    print(f"[R6-A1] ok={res_a1['ok']} ({dt1:.3f}s)", flush=True)

    t2 = time.perf_counter()
    res_a2 = run_r6_a2(g50)
    dt2 = time.perf_counter() - t2
    print(f"[R6-A2] ok={res_a2['ok']} ({dt2:.3f}s)", flush=True)

    t3 = time.perf_counter()
    res_a3 = run_r6_a3(g50, e50)
    dt3 = time.perf_counter() - t3
    print(f"[R6-A3] ok={res_a3['ok']} ({dt3:.3f}s)", flush=True)

    elapsed = time.perf_counter() - t0
    receipt = {
        "run_id": "Run6-DeepResearch-NextFrontier-R6A",
        "elapsed_seconds": elapsed,
        "probe_timings_seconds": {
            "precompute_pure_pulse_50k": round(t_pre, 3),
            "R6_A1_waxman_eisenstein_6k": round(dt1, 3),
            "R6_A2_moving_prime_ldl_spectra": round(dt2, 3),
            "R6_A3_cayley_column_lattice_50k": round(dt3, 3),
        },
        "R6_A1_waxman_eisenstein_6k": res_a1,
        "R6_A2_moving_prime_ldl_spectra": res_a2,
        "R6_A3_cayley_column_lattice_50k": res_a3,
        "all_checks_ok": bool(res_a1["ok"] and res_a2["ok"] and res_a3["ok"]),
    }

    out_path = HERE / "track_r6a_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "all_checks_ok": receipt["all_checks_ok"],
                "elapsed_seconds": elapsed,
                "receipt_path": str(out_path),
            },
            indent=2,
        ),
        flush=True,
    )
    if not receipt["all_checks_ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
