#!/usr/bin/env python3
"""
Probe R6-B — Honest Spectral-Transfer & Haar Equidistribution Falsification Test:
  Tests directly whether prime-gap-driven Squier Complex Timing Burau words `W_n(s)`
  (built from actual consecutive prime gaps & Pven-labeled crossing steps via pure-pulse
  `v4_common.rational_primes_and_factorizations`) converge toward Haar `U(2)` / `U(3)` / `SU(N)`
  Keating-Snaith moments `M_N(2k) = E[|det(I - e^{-i theta} U)|^{2k}]` (`k = 1, 2, 3`),
  and exposes any determinant-phase lock or subgroup/eigenphase bias honestly (`R6-GUARD-S2`)!
"""

from __future__ import annotations

from fractions import Fraction
import math
from typing import Dict, List, Tuple

import numpy as np

from v4_common import rational_primes_and_factorizations


def _keating_snaith_un_moment(n_dim: int, k_val: int) -> float:
    """Exact Haar U(N) Keating-Snaith moment M_N(2k) = prod_{j=1}^N (j-1)!(j+2k-1)! / ((j+k-1)!)^2."""
    prod = Fraction(1, 1)
    for j in range(1, n_dim + 1):
        num = math.factorial(j - 1) * math.factorial(j + 2 * k_val - 1)
        den = math.factorial(j + k_val - 1) ** 2
        prod *= Fraction(num, den)
    return float(prod)


def _burau_gen_np(n_dim: int, k_idx: int, t_c: complex) -> np.ndarray:
    M = np.eye(n_dim, dtype=np.complex128)
    j = k_idx - 1
    M[j, j] = -t_c
    if j - 1 >= 0:
        M[j - 1, j] = 1.0
    if j + 1 < n_dim:
        M[j + 1, j] = t_c
    return M


def _squier_H_np(n_dim: int, s_c: complex) -> np.ndarray:
    sb = np.conj(s_c)
    a = (s_c + sb).real
    H = np.zeros((n_dim, n_dim), dtype=np.complex128)
    for i in range(n_dim):
        H[i, i] = a
        if i + 1 < n_dim:
            H[i, i + 1] = -sb
            H[i + 1, i] = -s_c
    return H


def _char_poly_theta_moments(W: np.ndarray, thetas: np.ndarray) -> Tuple[float, float, float]:
    """Exact theta-average of |det(I - e^{-i theta} W)|^{2k} for k = 1, 2, 3 via eigenvalues."""
    eigs = np.linalg.eigvals(W)
    # |prod_j (1 - e^{-i theta} eig_j)|^2
    # Vectorized over thetas: shape (T, N)
    factors = 1.0 - np.exp(-1j * thetas)[:, None] * eigs[None, :]
    vals_sq = np.prod(np.abs(factors) ** 2, axis=1)
    return float(np.mean(vals_sq)), float(np.mean(vals_sq ** 2)), float(np.mean(vals_sq ** 3))


def run_r6_b() -> Dict[str, object]:
    # Pure-pulse rational primes up to 20,000 via strided marking from small primes <= 150
    rat_small = rational_primes_and_factorizations(150)
    small_ps: List[int] = rat_small["primes"]  # type: ignore[assignment]
    lim = 20000
    is_comp = bytearray(lim + 1)
    is_comp[0] = 1
    is_comp[1] = 1
    for p in small_ps:
        start = p * p
        if start <= lim:
            is_comp[start :: p] = b"\x01" * ((lim - start) // p + 1)
    primes = [n for n in range(3, lim + 1, 2) if not is_comp[n]]
    gaps = [(primes[i + 1] - primes[i]) // 2 for i in range(len(primes) - 1)]  # half-gaps g_n >= 1

    # Also compute exact LPF of the first interior odd composite in each gap > 1 (Pven driver!)
    pven_labels: List[int] = []
    for i in range(len(primes) - 1):
        p_cur = primes[i]
        p_nxt = primes[i + 1]
        if p_nxt - p_cur == 2:
            pven_labels.append(1)  # twin gap (no interior composite)
        else:
            m = p_cur + 2
            lpf = m
            for q in small_ps:
                if q * q > m:
                    break
                if m % q == 0:
                    lpf = q
                    break
            pven_labels.append(lpf)

    # Exact U(2) and U(3) Keating-Snaith benchmarks
    ks_u2 = [_keating_snaith_un_moment(2, k) for k in (1, 2, 3)]  # [3.0, 20.0, 175.0]
    ks_u3 = [_keating_snaith_un_moment(3, k) for k in (1, 2, 3)]  # [4.0, 50.0, 980.0]
    assert ks_u2 == [3.0, 20.0, 175.0]
    assert ks_u3 == [4.0, 50.0, 980.0]

    thetas = np.linspace(0.0, 2.0 * math.pi, 128, endpoint=False)

    # 1) Test 2x2 U(2) prime-gap braid words at smallest prime seed 2 + i (N = 5):
    #    Map half-gap parity/mod-2 + signed inverse crossings vs positive-only crossings!
    s5 = (3.0 + 4.0j) / 5.0
    t5 = s5 * s5  # (-7 + 24j) / 25 = psi_1(2 + i)
    H2_5 = _squier_H_np(2, s5)
    # Conjugate to standard unitary basis U = H^{1/2} M H^{-1/2} (just for norm sanity)
    g2_pos = [_burau_gen_np(2, 1, t5), _burau_gen_np(2, 2, t5)]
    g2_inv = [np.linalg.inv(M) for M in g2_pos]

    # Sample 400 non-overlapping prime-gap windows of word length L = 20:
    # (a) Positive-only crossings (det locked at (-t5)^L!)
    # (b) Signed crossings (gap increase -> M_k, gap decrease -> M_k^{-1}: varying writhe!)
    pos2_moms = []
    sig2_moms = []
    pos2_det_phases = []
    sig2_det_phases = []
    max_u2_eig_err = 0.0
    word_len = 20
    n_words = min(400, (len(gaps) - 2) // word_len)
    for w_idx in range(n_words):
        base = w_idx * word_len
        W_pos = np.eye(2, dtype=np.complex128)
        W_sig = np.eye(2, dtype=np.complex128)
        for step in range(word_len):
            g_cur = gaps[base + step]
            g_nxt = gaps[base + step + 1]
            gen_id = (pven_labels[base + step] + g_cur) % 2
            W_pos = g2_pos[gen_id] @ W_pos
            if g_nxt >= g_cur:
                W_sig = g2_pos[gen_id] @ W_sig
            else:
                W_sig = g2_inv[gen_id] @ W_sig
        eigs_p = np.linalg.eigvals(W_pos)
        max_u2_eig_err = max(max_u2_eig_err, float(np.max(np.abs(np.abs(eigs_p) - 1.0))))
        pos2_det_phases.append(complex(np.linalg.det(W_pos)))
        sig2_det_phases.append(complex(np.linalg.det(W_sig)))
        pos2_moms.append(_char_poly_theta_moments(W_pos, thetas))
        sig2_moms.append(_char_poly_theta_moments(W_sig, thetas))

    # Check determinant phase lock on positive-only words: all 400 have IDENTICAL det == (-t5)^20!
    expected_det_pos2 = (-t5) ** word_len
    pos2_det_spread = float(max(abs(d - expected_det_pos2) for d in pos2_det_phases))
    sig2_det_mean_abs = float(abs(np.mean(sig2_det_phases)))
    assert pos2_det_spread < 1e-11
    assert max_u2_eig_err < 1e-11

    # 2) Test 3x3 U(3) prime-gap braid words at smallest 3x3 prime seed 4 + i (N = 17):
    s17 = (15.0 + 8.0j) / 17.0
    t17 = s17 * s17  # (161 + 240j) / 289 = psi_1(4 + i)
    g3_pos = [_burau_gen_np(3, k, t17) for k in (1, 2, 3)]
    g3_inv = [np.linalg.inv(M) for M in g3_pos]

    pos3_moms = []
    sig3_moms = []
    pos3_det_phases = []
    sig3_det_phases = []
    max_u3_eig_err = 0.0
    for w_idx in range(n_words):
        base = w_idx * word_len
        W_pos = np.eye(3, dtype=np.complex128)
        W_sig = np.eye(3, dtype=np.complex128)
        for step in range(word_len):
            g_cur = gaps[base + step]
            g_nxt = gaps[base + step + 1]
            gen_id = (pven_labels[base + step] + g_cur) % 3
            W_pos = g3_pos[gen_id] @ W_pos
            if g_nxt >= g_cur:
                W_sig = g3_pos[gen_id] @ W_sig
            else:
                W_sig = g3_inv[gen_id] @ W_sig
        eigs_p = np.linalg.eigvals(W_pos)
        max_u3_eig_err = max(max_u3_eig_err, float(np.max(np.abs(np.abs(eigs_p) - 1.0))))
        pos3_det_phases.append(complex(np.linalg.det(W_pos)))
        sig3_det_phases.append(complex(np.linalg.det(W_sig)))
        pos3_moms.append(_char_poly_theta_moments(W_pos, thetas))
        sig3_moms.append(_char_poly_theta_moments(W_sig, thetas))

    expected_det_pos3 = (-t17) ** word_len
    pos3_det_spread = float(max(abs(d - expected_det_pos3) for d in pos3_det_phases))
    sig3_det_mean_abs = float(abs(np.mean(sig3_det_phases)))
    assert pos3_det_spread < 1e-11
    assert max_u3_eig_err < 1e-11

    mean_pos2 = [float(np.mean([m[k] for m in pos2_moms])) for k in range(3)]
    mean_sig2 = [float(np.mean([m[k] for m in sig2_moms])) for k in range(3)]
    mean_pos3 = [float(np.mean([m[k] for m in pos3_moms])) for k in range(3)]
    mean_sig3 = [float(np.mean([m[k] for m in sig3_moms])) for k in range(3)]

    return {
        "ok": True,
        "num_prime_gap_words": n_words,
        "word_length": word_len,
        "u2_keating_snaith_exact_M2_2k": ks_u2,
        "u2_pos_words_moments": mean_pos2,
        "u2_signed_words_moments": mean_sig2,
        "u2_pos_over_ks_ratios": [mean_pos2[k] / ks_u2[k] for k in range(3)],
        "u2_signed_over_ks_ratios": [mean_sig2[k] / ks_u2[k] for k in range(3)],
        "u2_pos_det_phase_lock_spread": pos2_det_spread,
        "u2_signed_det_mean_abs": sig2_det_mean_abs,
        "u2_max_eig_unit_err": max_u2_eig_err,
        "u3_keating_snaith_exact_M3_2k": ks_u3,
        "u3_pos_words_moments": mean_pos3,
        "u3_signed_words_moments": mean_sig3,
        "u3_pos_over_ks_ratios": [mean_pos3[k] / ks_u3[k] for k in range(3)],
        "u3_signed_over_ks_ratios": [mean_sig3[k] / ks_u3[k] for k in range(3)],
        "u3_pos_det_phase_lock_spread": pos3_det_spread,
        "u3_signed_det_mean_abs": sig3_det_mean_abs,
        "u3_max_eig_unit_err": max_u3_eig_err,
        "r6_guard_s2_note": "Fixed-length positive braid words lock det(W) = (-t)^L identically (coset of SU(N), never full U(N)); signed writhe unlocks the determinant phase, and moments quantify directly how close finite-length prime-gap words sit to Haar U(N).",
    }
