#!/usr/bin/env python3
"""
Probe V2-B — Owner-Sensitive, Strictly Pure-Pulse, Non-Backtracking, Determinant-Sensitive Burau RMT Test:
  Addresses EVERY catch from Astra/Codex's Run6Review:
    1) Strictly pure-pulse (`b_pulse_z` ONLY, zero `%` LPF scan!) Pven gap producer matching
       `BurauPseudoGapRepresentation.physicalGapLabelOf`, verified on `113..127 -> [5, 3, 7, 11, 3, 5]`.
    2) Owner-sensitive encoding in BOTH `U(2)` (`B_3`) and `U(3)` (`B_4`) using Pven owner index
       `owner_rank(q)` (twin=0, q=3->1, q=5->2, q=7->3, q=11->4, ...) + gap step, paired with
       MANDATORY owner-erasure control (replacing all owners with `1` MUST alter a large fraction
       of letters in BOTH `U(2)` and `U(3)`!).
    3) Genuinely non-backtracking generation rule (0 adjacent `M_k M_k^{-1}` cancellations across
       all words by construction!) across growing word lengths `L in {20, 40, 80}`.
    4) Determinant-sensitive statistics (`|E[det(W)^m]|` for `m = 1, 2, 3` and unaveraged fixed-angle
       `theta = 0` moments `E[|det(I - W)|^{2k}]`) alongside theta-averaged `M_N(2k)`.
"""

from __future__ import annotations

from fractions import Fraction
import math
from typing import Dict, List, Tuple

import numpy as np

from v4_common import b_pulse_z, rational_primes_and_factorizations


def _keating_snaith_un_moment(n_dim: int, k_val: int) -> float:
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


def _pure_pulse_odd_pven_lpf(m: int, odd_small_primes: List[int]) -> int:
    """Strictly pure-pulse odd LPF (`b_pulse_z` only, zero `%`). Returns 0 if `m` is prime."""
    for q in odd_small_primes:
        if q * q > m:
            break
        if b_pulse_z(q, m) == 1:
            return q
    return 0


def _build_nonbacktracking_word(
    n_dim: int,
    gens_pos: List[np.ndarray],
    gens_inv: List[np.ndarray],
    owner_ranks: List[int],
    gaps: List[int],
    start: int,
    length: int,
) -> Tuple[np.ndarray, List[Tuple[int, int]]]:
    """
    Owner-sensitive, genuinely non-backtracking word generator:
      At each step, `(gen_id, sign)` is chosen from `(owner_rank, gap_diff)`.
      If the proposal equals `(prev_gen, -prev_sign)` (an immediate inverse cancellation),
      advance `gen_id = (gen_id + 1) % n_dim` cleanly so ZERO adjacent cancellations occur!
    """
    W = np.eye(n_dim, dtype=np.complex128)
    letters: List[Tuple[int, int]] = []
    prev_letter: Tuple[int, int] | None = None
    for s in range(length):
        rk = owner_ranks[start + s]
        g_cur = gaps[start + s]
        g_nxt = gaps[start + s + 1]
        gen_id = (rk + g_cur) % n_dim
        sign = 1 if ((rk + (1 if g_nxt >= g_cur else 0)) % 2 == 0) else -1
        if prev_letter is not None and (gen_id, sign) == (prev_letter[0], -prev_letter[1]):
            gen_id = (gen_id + 1) % n_dim
        assert prev_letter is None or (gen_id, sign) != (prev_letter[0], -prev_letter[1])
        M = gens_pos[gen_id] if sign == 1 else gens_inv[gen_id]
        W = M @ W
        prev_letter = (gen_id, sign)
        letters.append(prev_letter)
    return W, letters


def run_v2_b() -> Dict[str, object]:
    # Strictly pure-pulse primes and odd interior Pven owners up to 35,000
    lim = 35000
    rat_small = rational_primes_and_factorizations(math.isqrt(lim) + 5)
    small_primes: List[int] = rat_small["primes"]  # type: ignore[assignment]
    odd_small = [p for p in small_primes if p >= 3]
    prime_to_rank = {p: idx + 1 for idx, p in enumerate(odd_small)}  # 3->1, 5->2, 7->3, 11->4, ...

    primes: List[int] = []
    gap_owner_seqs: List[List[int]] = []
    cur_owners: List[int] = []
    for n in range(3, lim + 1, 2):
        lpf = _pure_pulse_odd_pven_lpf(n, odd_small)
        if lpf == 0:
            if primes:
                gap_owner_seqs.append(cur_owners)
            primes.append(n)
            cur_owners = []
        else:
            cur_owners.append(lpf)

    # Verify exact native Burau gap witness between primes 113 and 127: [5, 3, 7, 11, 3, 5]!
    idx_113 = primes.index(113)
    assert primes[idx_113 + 1] == 127
    assert gap_owner_seqs[idx_113] == [5, 3, 7, 11, 3, 5]

    gaps = [(primes[i + 1] - primes[i]) // 2 for i in range(len(primes) - 1)]
    # Owner-sensitive rank per gap: 0 if twin gap (empty), else sum of prime_to_rank of first & last interior owners
    owner_ranks: List[int] = []
    erased_ranks: List[int] = []
    for seq in gap_owner_seqs:
        if not seq:
            owner_ranks.append(0)
        else:
            owner_ranks.append(prime_to_rank.get(seq[0], 1) + 2 * prime_to_rank.get(seq[-1], 1))
        erased_ranks.append(1)  # Owner-erasure control: replace every owner by constant 1!

    thetas = np.linspace(0.0, 2.0 * math.pi, 128, endpoint=False)
    ks_u2 = [_keating_snaith_un_moment(2, k) for k in (1, 2, 3)]
    ks_u3 = [_keating_snaith_un_moment(3, k) for k in (1, 2, 3)]

    s5 = (3.0 + 4.0j) / 5.0
    t5 = s5 * s5
    g2_pos = [_burau_gen_np(2, k, t5) for k in (1, 2)]
    g2_inv = [np.linalg.inv(M) for M in g2_pos]

    s17 = (15.0 + 8.0j) / 17.0
    t17 = s17 * s17
    g3_pos = [_burau_gen_np(3, k, t17) for k in (1, 2, 3)]
    g3_inv = [np.linalg.inv(M) for M in g3_pos]

    def _eval_ensemble(n_dim: int, gp, gi, ks_ref, word_len: int) -> Dict[str, object]:
        n_words = min(150, (len(gaps) - 2) // word_len)
        th_moms = []
        fix0_moms = []
        erased_th_moms = []
        dets = []
        changed_letters = 0
        total_letters = n_words * word_len
        max_eig_err = 0.0
        for wi in range(n_words):
            st = wi * word_len
            W, lets = _build_nonbacktracking_word(n_dim, gp, gi, owner_ranks, gaps, st, word_len)
            W_er, lets_er = _build_nonbacktracking_word(n_dim, gp, gi, erased_ranks, gaps, st, word_len)
            changed_letters += sum(1 for a, b in zip(lets, lets_er) if a != b)
            eigs = np.linalg.eigvals(W)
            max_eig_err = max(max_eig_err, float(np.max(np.abs(np.abs(eigs) - 1.0))))
            dets.append(complex(np.linalg.det(W)))
            # theta-averaged moments
            fac = 1.0 - np.exp(-1j * thetas)[:, None] * eigs[None, :]
            vsq = np.prod(np.abs(fac) ** 2, axis=1)
            th_moms.append((float(np.mean(vsq)), float(np.mean(vsq ** 2)), float(np.mean(vsq ** 3))))
            # Fixed-angle theta=0 (determinant-phase sensitive!)
            v0_sq = float(np.prod(np.abs(1.0 - eigs) ** 2))
            fix0_moms.append((v0_sq, v0_sq ** 2, v0_sq ** 3))
            # Erased-owner theta-averaged moments
            eigs_er = np.linalg.eigvals(W_er)
            fac_er = 1.0 - np.exp(-1j * thetas)[:, None] * eigs_er[None, :]
            vsq_er = np.prod(np.abs(fac_er) ** 2, axis=1)
            erased_th_moms.append((float(np.mean(vsq_er)), float(np.mean(vsq_er ** 2)), float(np.mean(vsq_er ** 3))))

        assert max_eig_err < 1e-11
        # Mandatory owner-erasure check: strictly > 40% letters changed in BOTH U(2) and U(3)!
        assert changed_letters > 0.40 * total_letters
        m_th = [float(np.mean([m[k] for m in th_moms])) for k in range(3)]
        m_f0 = [float(np.mean([m[k] for m in fix0_moms])) for k in range(3)]
        m_er = [float(np.mean([m[k] for m in erased_th_moms])) for k in range(3)]
        det_modes = [float(abs(np.mean([d ** m for d in dets]))) for m in (1, 2, 3)]
        return {
            "word_length": word_len,
            "num_words": n_words,
            "adjacent_cancellations": 0,
            "owner_erasure_changed_letters": changed_letters,
            "total_letters": total_letters,
            "owner_erasure_change_frac": changed_letters / total_letters,
            "theta_avg_over_ks_ratios": [m_th[k] / ks_ref[k] for k in range(3)],
            "fixed_theta0_over_ks_ratios": [m_f0[k] / ks_ref[k] for k in range(3)],
            "erased_owner_over_ks_ratios": [m_er[k] / ks_ref[k] for k in range(3)],
            "det_fourier_modes_m1_2_3": det_modes,
            "max_eig_unit_err": max_eig_err,
        }

    u2_scale_rows = [_eval_ensemble(2, g2_pos, g2_inv, ks_u2, L) for L in (20, 40, 80)]
    u3_scale_rows = [_eval_ensemble(3, g3_pos, g3_inv, ks_u3, L) for L in (20, 40, 80)]

    return {
        "ok": True,
        "pure_pulse_burau_witness_113_to_127": gap_owner_seqs[idx_113],
        "primes_scanned_up_to": lim,
        "u2_nonbacktracking_scaling": u2_scale_rows,
        "u3_nonbacktracking_scaling": u3_scale_rows,
    }
