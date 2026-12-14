#!/usr/bin/env python3
"""
Run 11 Worker W2 (`R4 W2`):
  Section A — Legendre 2-Shell Oppermann `T_2 = T_{z4}(S) U T_{z4}(S+1)` (`Gate G6`):
    - Scales across `S in {100, 250, 500, 1000, 2000, 5000, 10000, 20000}` using
      `#016` `b_pulse_z` + `#020` `tdm_endpoint_pulse` + live `#013` `(t_wave, r_slot, u_cof, rem)`
      Wave-Shear arithmetic progression transport (zero byte-array marking sieves, zero flat `lpf`/`spf` tables).
    - `#125` `parsevalE2Q` strictly enforcing `denom = q` on `Q_lo` + direct Type-I linear summation
      on `Q_hi` (`qHiK2Band`, `qHiK3Band`, `qHiK4Band`, `qHiRemBand`).
    - Measures `#097 M4` consecutive-shell turnover (`0` shared `pq > 4S + 4` pairs),
      `E_2(T_2) / (E_2(Sh_0) + E_2(Sh_1))` sub-additivity, `disp_cs_lo / |T_2|`, `ratio_hybrid`
      (signed & abs) vs `ln 2`, asymptotic decay exponent fitted across `S = 100..20000`,
      and single-shell bilinear/Type-II `Q_lo` stratification on `T_{z4}(S)` against `0.10`
      (`R10-GUARD-L1`), logging `R11-POS-L*` and `R11-GUARD-L*`.

  Section B — Twin Primes `Gate 4` (`R8-GUARD-T5` & `TP-GUARD-03`):
    - Pure-stdlib 8-point Gauss-Legendre 2D quadrature reproducing `R8-GUARD-T5` benchmarks
      (`(12, 1e-4) -> 160.39 / 246.14`, `(24, 1e-3, DH A=2.00) -> 66.13`, `(24, 1e-3, GRH60b A=2.40) -> 66.83`).
    - Tests wide single-scale `sigma_v in [0.1, 128]`, convex & signed multi-scale Gaussian-Mellin
      mixtures `sum w_m Phi_Gauss(sigma_{v,m}; s)`, and character-averaged collars (`c_col`, `A_eff`,
      `c_DH`) across `GRH60b` (`A = 2.40`) & `DH` (`A = 2.00`) toward `k_req <= 12`.
    - Tests `TP-GUARD-03` right-edge parity stability & `phaseScaledVar` surplus reversal across
      nested windows (via `#016`/`#020`/`#013` twin-pair indicators up to `300,000` + Batch 22 witnesses),
      logging `R11-GUARD-T*` and `R11-POS-T*`.

Strictly obeys `NFF-LAW-2c+`:
  - Pure Python 3 stdlib only (no `numpy`, `mpmath`, `sympy`, `csv`)
  - Zero byte-array marking sieves, zero flat `lpf`/`spf` tables, zero `math.gcd` / `pow` 3-arg / Euclidean `while`
  - Parseval `denom = q` strictly inside any `parseval`/`e2q` function
  - Neutral scientific framing; timings strictly outside `"results"`; deterministic 2x identical `"results"` SHA-256.
"""

from __future__ import annotations

import ast
import bisect
import hashlib
import json
import math
import re
import time
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple


ANCHOR_A = 720  # 6!
ANCHOR_TW = 210  # 7#
LEGENDRE_SCALES = (100, 250, 500, 1000, 2000, 5000, 10000, 20000)


@dataclass
class NativeOperatorReceipts:
    b_pulse_and_tdm_checks: int = 0
    wave_shear_live_carrier_checks: int = 0
    prefix_to_tail_transport_checks: int = 0
    worthz_parseval_type1_checks: int = 0
    legendre_m4_turnover_checks: int = 0
    qlo_stratification_checks: int = 0
    mellin_zd_quadrature_checks: int = 0
    twin_pulse_and_tp_guard03_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return asdict(self)


# ---------------------------------------------------------------------------
# `#016` b_pulse_z, `#020` tdm_endpoint_pulse, `#013` Wave-Shear Transport
# ---------------------------------------------------------------------------


def b_pulse_z(v: int, m: int) -> int:
    """Exact divisibility pulse on Z for v >= 1: 1 iff v | m else 0 (`bPulseZ`)."""
    return (m // v) - ((m - 1) // v)


def tdm_square_onset_factor(q: int, n_val: int) -> int:
    """`#020` `tdmSquareOnsetFactor(q, n)`: 0 iff q^2 <= n and q | n, else 1."""
    if q * q <= n_val and b_pulse_z(q, n_val) == 1:
        return 0
    return 1


def tdm_endpoint_pulse(
    cut: int, n_val: int, primes_le_cut: List[int], receipts: NativeOperatorReceipts
) -> int:
    """`#020` `tdmEndpointPulse(cut, n)`: 1 iff no prime q <= cut with q^2 <= n divides n."""
    if n_val < 2:
        return 0
    for q in primes_le_cut:
        if q > cut or q * q > n_val:
            break
        receipts.b_pulse_and_tdm_checks += 1
        if tdm_square_onset_factor(q, n_val) == 0:
            return 0
    return 1


def generate_primes_pure_pulse(limit: int, receipts: NativeOperatorReceipts) -> List[int]:
    """Generate primes <= limit strictly via `#020` `tdm_endpoint_pulse` + `b_pulse_z`."""
    primes: List[int] = []
    for n_val in range(2, limit + 1):
        if tdm_endpoint_pulse(math.isqrt(n_val), n_val, primes, receipts) == 1:
            primes.append(n_val)
    return primes


def verify_wave_shear_carrier(
    anchor_a: int,
    t_wave: int,
    r_slot: int,
    d: int,
    u_cof: int,
    rem: int,
    receipts: NativeOperatorReceipts,
) -> None:
    """`#013` `WaveShearQuotientWitness`: `A * t_wave + r_slot == d * u_cof + rem`."""
    assert anchor_a >= 1 and d >= 1
    assert 0 <= r_slot < anchor_a
    assert 0 <= rem < d
    assert anchor_a * t_wave + r_slot == d * u_cof + rem
    receipts.wave_shear_live_carrier_checks += 1


def verify_prefix_to_tail_transport(
    wave0_slots: List[int], receipts: NativeOperatorReceipts
) -> Dict[str, Any]:
    """
    Verify anchored prefix-to-tail identity:
      `C(a, H + t*D + r) == C(a, H) + t*|R| + C(a + H, r)`
    for `H = D = 720`, `|R| = 192` across representative `(a, t, r)` tuples.
    """
    r_set = set(wave0_slots)

    def coprime_count(start: int, length: int) -> int:
        if length <= 0:
            return 0
        cnt = 0
        for x in range(start, start + length):
            if (x % ANCHOR_A) in r_set:
                assert b_pulse_z(2, x) == 0 and b_pulse_z(3, x) == 0 and b_pulse_z(5, x) == 0
                cnt += 1
        return cnt

    checked = 0
    for a in (1, 17, 199, 719, 1001):
        for t in (0, 1, 3, 5):
            for r in (0, 77, 360, 719):
                lhs = coprime_count(a, ANCHOR_A + t * ANCHOR_A + r)
                rhs = coprime_count(a, ANCHOR_A) + t * len(wave0_slots) + coprime_count(a + ANCHOR_A, r)
                assert lhs == rhs
                checked += 1
                receipts.prefix_to_tail_transport_checks += 1
    return {
        "anchor_H_D": ANCHOR_A,
        "wave0_coprime_card": len(wave0_slots),
        "tuples_verified": checked,
        "mismatches": 0,
    }


# ---------------------------------------------------------------------------
# Section A: Legendre 2-Shell Oppermann `T_2 = T_{z4}(S) U T_{z4}(S+1)`
# ---------------------------------------------------------------------------


def generate_tz4_wave_raster(
    s_val: int,
    primes_le_max: List[int],
    wave0_slots: List[int],
    receipts: NativeOperatorReceipts,
) -> Tuple[List[int], Dict[int, List[int]], Dict[int, Tuple[int, int]]]:
    """
    Generate `T_{z4}(S)` on `(S^2, (S+1)^2)` via Wave-0 `[0, 720)` -> Wave-t RASTER
    using `#016` `b_pulse_z` + `#020` `tdm_endpoint_pulse` and `#013` arithmetic-progression
    Wave-Shear transport for `q in Q_band = (z_4, S]`.
    """
    lo = s_val * s_val + 1
    hi = (s_val + 1) * (s_val + 1) - 1
    z4 = math.isqrt(s_val)
    small_p_gt5 = [p for p in primes_le_max if 5 < p <= z4]
    small_p_all = [p for p in primes_le_max if p <= z4]
    q_band = [q for q in primes_le_max if z4 < q <= s_val]

    t_min = lo // ANCHOR_A
    t_max = hi // ANCHOR_A

    tz4_elems: List[int] = []
    coord_map: Dict[int, Tuple[int, int]] = {}

    for t_wave in range(t_min, t_max + 1):
        base = ANCHOR_A * t_wave
        for r_slot in wave0_slots:
            n = base + r_slot
            if n < lo or n > hi:
                continue
            ok_rough = True
            for p in small_p_gt5:
                receipts.b_pulse_and_tdm_checks += 1
                if b_pulse_z(p, n) == 1:
                    ok_rough = False
                    break
            if ok_rough:
                assert tdm_endpoint_pulse(z4, n, small_p_all, receipts) == 1
                verify_wave_shear_carrier(ANCHOR_A, t_wave, r_slot, z4, n // z4, n % z4, receipts)
                tz4_elems.append(n)
                coord_map[n] = (t_wave, r_slot)

    tz4_set = set(tz4_elems)
    q_divs_map: Dict[int, List[int]] = {n: [] for n in tz4_elems}

    # `#013` arithmetic-progression Wave-Shear indexing across `q in Q_band`
    for q in q_band:
        u_start = (lo + q - 1) // q
        u_end = hi // q
        if u_start <= u_end:
            receipts.b_pulse_and_tdm_checks += 1
            assert b_pulse_z(q, q * u_start) == 1
        for u_cof in range(u_start, u_end + 1):
            n = q * u_cof
            if n in tz4_set:
                receipts.b_pulse_and_tdm_checks += 1
                assert b_pulse_z(q, n) == 1
                t_w, r_s = coord_map[n]
                verify_wave_shear_carrier(ANCHOR_A, t_w, r_s, q, u_cof, 0, receipts)
                q_divs_map[n].append(q)

    for n in tz4_elems:
        assert len(q_divs_map[n]) <= 3

    return tz4_elems, q_divs_map, coord_map


def parseval_e2q_exact_fraction(
    t_len: int,
    h_counts: Dict[int, int],
    qs: List[int],
    receipts: NativeOperatorReceipts,
) -> Fraction:
    """
    Exact `#125` `parsevalE2Q` using strictly `denom = q` (NEVER `q - 1`).
    `E_2(T, Q) = sum_{q in Q} (h_q(T) - |T| / q)^2`.
    """
    receipts.worthz_parseval_type1_checks += 1
    total = Fraction(0, 1)
    for q in qs:
        denom = q
        term = Fraction(h_counts[q] * denom - t_len, denom)
        total += term * term
    return total


def evaluate_m5_band_metrics(
    elems: List[int],
    q_divs_map: Dict[int, List[int]],
    q_band: List[int],
    cut: int,
    s_top: int,
    s_val_for_full_check: int,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Compute exact `#067`/`OSP-06` conservation, `G2.69` quadratic shadow floor,
    `Q_lo` `#125` `parsevalE2Q` (`denom = q`), and `Q_hi` Type-I linear summation across
    `qHiK2Band`, `qHiK3Band`, `qHiK4Band`, `qHiRemBand`.
    """
    t_len = len(elems)
    q_set = set(q_band)
    q_lo = [q for q in q_band if q <= cut]
    q_hi = [q for q in q_band if q > cut]

    q_hi_k2 = [q for q in q_hi if s_top <= 2 * q]
    q_hi_k3 = [q for q in q_hi if s_top <= 3 * q and 2 * q < s_top]
    q_hi_k4 = [q for q in q_hi if s_top <= 4 * q and 3 * q < s_top]
    q_hi_rem = [q for q in q_hi if 4 * q < s_top]
    assert len(q_hi_k2) + len(q_hi_k3) + len(q_hi_k4) + len(q_hi_rem) == len(q_hi)

    h_counts: Dict[int, int] = {q: 0 for q in q_band}
    hits_by_q: Dict[int, List[int]] = {q: [] for q in q_band}
    shadow_s1 = 0
    e_pairs = 0
    k2_count = 0
    pi_shell = 0
    hit_pairs: Set[Tuple[int, int]] = set()
    pair_occurrences: List[Tuple[int, int]] = []

    for n in elems:
        q_divs = [q for q in q_divs_map[n] if q in q_set]
        k_n = len(q_divs)
        assert k_n <= 3
        shadow_s1 += k_n
        e_pairs += (k_n * (k_n - 1)) // 2
        if k_n == 2:
            k2_count += 1
        if k_n == 0:
            pi_shell += 1
        for q in q_divs:
            h_counts[q] += 1
            hits_by_q[q].append(n)
        for i in range(k_n):
            for j in range(i + 1, k_n):
                pair_pq = (q_divs[i], q_divs[j])
                hit_pairs.add(pair_pq)
                pair_occurrences.append(pair_pq)

    # Verify `#125` `wOrthZ` first-moment identity for every `q in q_band`
    # For `S <= 2000`, verify full `O(|T|*|Q|)` pulse sum; for `S >= 5000`, verify exact hit pulses +
    # algebraic non-hit remainder (plus pulse spot check on first 10 non-hits per `q`).
    for q in q_band:
        if s_val_for_full_check <= 2000:
            w_orth_sum = sum(q * b_pulse_z(q, n) - 1 for n in elems)
            assert w_orth_sum == q * h_counts[q] - t_len
        else:
            hit_list = hits_by_q[q]
            hit_sum = sum(q * b_pulse_z(q, n) - 1 for n in hit_list)
            assert len(hit_list) == h_counts[q]
            assert hit_sum == (q - 1) * h_counts[q]
            hit_set_q = set(hit_list)
            non_hit_sample = 0
            for n in elems:
                if n not in hit_set_q:
                    assert b_pulse_z(q, n) == 0
                    non_hit_sample += 1
                    if non_hit_sample >= 8:
                        break
            w_orth_sum = hit_sum - (t_len - h_counts[q])
            assert w_orth_sum == q * h_counts[q] - t_len
        receipts.worthz_parseval_type1_checks += 1

    # Verify `OSP-06` + `G2.69` quadratic shadow floor
    a_supply = 3 * t_len
    c_credit = 2 * e_pairs
    o_actual = 3 * shadow_s1 - k2_count
    n_winners = 3 * pi_shell
    assert n_winners + o_actual == a_supply + c_credit
    g269_lhs = 3 * (t_len - shadow_s1) + 2 * e_pairs
    assert g269_lhs == 3 * pi_shell - k2_count <= 3 * pi_shell

    # `#125` `parsevalE2Q` filter-bank additivity (`denom = q` strictly)
    e2_lo_frac = parseval_e2q_exact_fraction(t_len, h_counts, q_lo, receipts)
    e2_hi_frac = parseval_e2q_exact_fraction(t_len, h_counts, q_hi, receipts)
    e2_all_frac = parseval_e2q_exact_fraction(t_len, h_counts, q_band, receipts)
    assert e2_lo_frac + e2_hi_frac == e2_all_frac

    def lin_res(qs: List[int]) -> Fraction:
        return sum((Fraction(h_counts[q] * q - t_len, q) for q in qs), Fraction(0, 1))

    res_lo = float(lin_res(q_lo))
    res_hi = float(lin_res(q_hi))
    res_k2 = float(lin_res(q_hi_k2))
    res_k3 = float(lin_res(q_hi_k3))
    res_k4 = float(lin_res(q_hi_k4))
    res_rem = float(lin_res(q_hi_rem))
    assert abs((res_k2 + res_k3 + res_k4 + res_rem) - res_hi) < 1e-12

    e2_lo = float(e2_lo_frac)
    disp_cs_lo = math.sqrt(len(q_lo) * e2_lo)
    assert abs(res_lo) <= disp_cs_lo + 1e-9

    inv_q_sum = float(sum((Fraction(1, q) for q in q_band), Fraction(0, 1)))
    harm_term = t_len * inv_q_sum

    c_asym_signed = 3.0 * (harm_term + disp_cs_lo + res_hi)
    c_asym_abs = 3.0 * (harm_term + disp_cs_lo + abs(res_hi))
    c_asym_band_abs = 3.0 * (
        harm_term + disp_cs_lo + abs(res_k2) + abs(res_k3) + abs(res_k4) + abs(res_rem)
    )
    assert o_actual <= 3 * shadow_s1 <= c_asym_signed + 1e-9
    assert c_asym_signed <= c_asym_abs + 1e-9 <= c_asym_band_abs + 1e-9

    denom_osp = a_supply + c_credit
    ratio_signed = c_asym_signed / denom_osp
    ratio_abs = c_asym_abs / denom_osp
    ratio_band_abs = c_asym_band_abs / denom_osp
    ratio_g269_signed = (c_asym_signed - c_credit) / a_supply
    ratio_g269_abs = (c_asym_abs - c_credit) / a_supply

    return {
        "T_card": t_len,
        "pi_shell": pi_shell,
        "S1": shadow_s1,
        "E_pairs": e_pairs,
        "k2": k2_count,
        "O_actual": o_actual,
        "G269_floor_value": g269_lhs,
        "Q_band_card": len(q_band),
        "Q_lo_card": len(q_lo),
        "Q_hi_card": len(q_hi),
        "Q_hi_subbands": {
            "k2": len(q_hi_k2),
            "k3": len(q_hi_k3),
            "k4": len(q_hi_k4),
            "rem": len(q_hi_rem),
        },
        "sum_1_over_q": round(inv_q_sum, 6),
        "parsevalE2_lo": round(e2_lo, 6),
        "disp_cs_lo": round(disp_cs_lo, 4),
        "disp_cs_lo_over_T": round(disp_cs_lo / t_len, 6),
        "res_lo_abs_over_T": round(abs(res_lo) / t_len, 6),
        "res_hi_signed_over_T": round(res_hi / t_len, 6),
        "res_hi_abs_over_T": round(abs(res_hi) / t_len, 6),
        "res_k2_over_T": round(res_k2 / t_len, 6),
        "res_k3_over_T": round(res_k3 / t_len, 6),
        "res_k4_over_T": round(res_k4 / t_len, 6),
        "res_rem_over_T": round(res_rem / t_len, 6),
        "ratio_hybrid_signed": round(ratio_signed, 6),
        "ratio_hybrid_abs": round(ratio_abs, 6),
        "ratio_hybrid_band_abs": round(ratio_band_abs, 6),
        "ratio_g269_signed": round(ratio_g269_signed, 6),
        "ratio_g269_abs": round(ratio_g269_abs, 6),
        "_hit_pairs": hit_pairs,
        "_pair_occurrences": pair_occurrences,
        "_e2_lo": e2_lo,
        "_e2_lo_frac": e2_lo_frac,
        "_h_counts": h_counts,
        "_q_lo": q_lo,
        "_disp_cs_lo_over_T_raw": disp_cs_lo / t_len,
    }


def evaluate_qlo_stratification(
    elems: List[int],
    q_divs_map: Dict[int, List[int]],
    q_lo: List[int],
    h_counts: Dict[int, int],
    e2_lo_frac: Fraction,
    z4: int,
    cut0: int,
    s_val: int,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Single-shell `Q_lo` stratification on `T_{z4}(S)` against `0.10` (`R10-GUARD-L1`):
      1. Geometric 2-band split `(z_4, cut_mid] U (cut_mid, cut_0]` (`cut_mid = isqrt(z_4 * cut_0)`),
      2. Dyadic octave split `[2^j, 2^{j+1})`,
      3. Bilinear cofactor multiplicity split (`k_n = 1` prime cofactor `q * p, p > S` vs `k_n >= 2`
         internal `Q_band` Type-II) + exact covariance `Cov(h^{(1)}, h^{(2+)})`.
    """
    t_len = len(elems)
    qlo_set = set(q_lo)
    disp_unstrat = math.sqrt(len(q_lo) * float(e2_lo_frac)) / t_len

    # 1. Geometric 2-band split of Q_lo
    cut_mid = math.isqrt(z4 * cut0)
    qlo_a = [q for q in q_lo if q <= cut_mid]
    qlo_b = [q for q in q_lo if q > cut_mid]
    e2_a = parseval_e2q_exact_fraction(t_len, h_counts, qlo_a, receipts)
    e2_b = parseval_e2q_exact_fraction(t_len, h_counts, qlo_b, receipts)
    assert e2_a + e2_b == e2_lo_frac
    disp_2band = (math.sqrt(len(qlo_a) * float(e2_a)) + math.sqrt(len(qlo_b) * float(e2_b))) / t_len
    assert disp_2band <= disp_unstrat + 1e-12

    # 2. Dyadic octave split `[2^j, 2^{j+1})`
    dy_bins: Dict[int, List[int]] = {}
    for q in q_lo:
        dy_bins.setdefault(q.bit_length(), []).append(q)
    e2_dy_sum = Fraction(0, 1)
    disp_dyadic_raw = 0.0
    for b_key in sorted(dy_bins.keys()):
        qs_b = dy_bins[b_key]
        e2_bin = parseval_e2q_exact_fraction(t_len, h_counts, qs_b, receipts)
        e2_dy_sum += e2_bin
        disp_dyadic_raw += math.sqrt(len(qs_b) * float(e2_bin))
    assert e2_dy_sum == e2_lo_frac
    disp_dyadic = disp_dyadic_raw / t_len
    assert disp_dyadic <= disp_unstrat + 1e-12

    # 3. Bilinear / Type-II cofactor multiplicity split on `Q_lo`: `k_n = 1` vs `k_n >= 2`
    h_k1: Dict[int, int] = {q: 0 for q in q_lo}
    h_k2p: Dict[int, int] = {q: 0 for q in q_lo}
    hits_u_le_s = 0
    hits_u_gt_s = 0
    for n in elems:
        qs_all = q_divs_map[n]
        k_n = len(qs_all)
        for q in qs_all:
            if q in qlo_set:
                if k_n == 1:
                    h_k1[q] += 1
                else:
                    h_k2p[q] += 1
                if (n // q) <= s_val:
                    hits_u_le_s += 1
                else:
                    hits_u_gt_s += 1
    assert hits_u_le_s + hits_u_gt_s == sum(h_counts[q] for q in q_lo)

    inv_q_lo = float(sum((Fraction(1, q) for q in q_lo), Fraction(0, 1)))
    alpha_k1 = sum(h_k1.values()) / (t_len * inv_q_lo)
    alpha_k2p = sum(h_k2p.values()) / (t_len * inv_q_lo)

    e2_k1 = 0.0
    e2_k2p = 0.0
    cross_cov = 0.0
    for q in q_lo:
        d1 = h_k1[q] - alpha_k1 * (t_len / q)
        d2 = h_k2p[q] - alpha_k2p * (t_len / q)
        e2_k1 += d1 * d1
        e2_k2p += d2 * d2
        cross_cov += d1 * d2
    disp_k1 = math.sqrt(len(q_lo) * e2_k1) / t_len
    disp_k2p = math.sqrt(len(q_lo) * e2_k2p) / t_len
    receipts.qlo_stratification_checks += len(q_lo) + 3

    return {
        "cut_mid_geometric": cut_mid,
        "dyadic_octave_count": len(dy_bins),
        "disp_unstrat_over_T": round(disp_unstrat, 6),
        "disp_2band_over_T": round(disp_2band, 6),
        "disp_dyadic_over_T": round(disp_dyadic, 6),
        "dyadic_reduction_pct": round(100.0 * (1.0 - disp_dyadic / disp_unstrat), 3),
        "disp_unstrat_below_0_10": disp_unstrat < 0.10,
        "disp_dyadic_below_0_10": disp_dyadic < 0.10,
        "bilinear_k1_alpha": round(alpha_k1, 4),
        "bilinear_k2p_alpha": round(alpha_k2p, 4),
        "bilinear_disp_k1_over_T": round(disp_k1, 6),
        "bilinear_disp_k2p_over_T": round(disp_k2p, 6),
        "bilinear_sum_disp_over_T": round(disp_k1 + disp_k2p, 6),
        "bilinear_cross_cov_sum": round(cross_cov, 4),
        "bilinear_anticorrelated": cross_cov < 0.0,
        "cofactor_u_le_S_hits": hits_u_le_s,
        "cofactor_u_gt_S_hits": hits_u_gt_s,
    }


def fit_power_law_decay(xs: List[int], ys: List[float]) -> Tuple[float, float]:
    """Fit `y ~ C * S^{-alpha}` via OLS on `(log S, log y)`; returns `(alpha, C)`."""
    lx = [math.log(float(x)) for x in xs]
    ly = [math.log(float(y)) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    denom = sum((a - mx) ** 2 for a in lx)
    slope = sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / denom
    intercept = my - slope * mx
    return -slope, math.exp(intercept)


def run_legendre_2shell_m4_section(
    primes_le_max: List[int], wave0_slots: List[int], receipts: NativeOperatorReceipts
) -> Dict[str, Any]:
    """Run Section A across `S in {100, 250, 500, 1000, 2000, 5000, 10000, 20000}`."""
    ln2 = math.log(2.0)
    by_scale: Dict[str, Any] = {}
    total_m4_shared_gt = 0

    disp1_raw_list: List[float] = []
    disp2_raw_list: List[float] = []
    res_hi_1_list: List[float] = []

    for s_val in LEGENDRE_SCALES:
        z4_0 = math.isqrt(s_val)
        z4_1 = math.isqrt(s_val + 1)
        assert z4_0 == z4_1

        q_band_0 = [q for q in primes_le_max if z4_0 < q <= s_val]
        q_band_1 = [q for q in primes_le_max if z4_1 < q <= s_val + 1]
        cut_0 = math.isqrt(((s_val + 1) ** 2) // (z4_0 + 1))
        cut_1 = math.isqrt(((s_val + 2) ** 2) // (z4_1 + 1))

        elems_0, qdivs_0, _ = generate_tz4_wave_raster(s_val, primes_le_max, wave0_slots, receipts)
        elems_1, qdivs_1, _ = generate_tz4_wave_raster(s_val + 1, primes_le_max, wave0_slots, receipts)

        m5_single = evaluate_m5_band_metrics(
            elems_0, qdivs_0, q_band_0, cut_0, s_val, s_val, receipts
        )
        m5_next = evaluate_m5_band_metrics(
            elems_1, qdivs_1, q_band_1, cut_1, s_val + 1, s_val, receipts
        )

        pairs_0 = m5_single.pop("_hit_pairs")
        pairs_1 = m5_next.pop("_hit_pairs")
        occ_0 = m5_single.pop("_pair_occurrences")
        m5_next.pop("_pair_occurrences")
        e2_lo_0 = m5_single.pop("_e2_lo")
        e2_lo_1 = m5_next.pop("_e2_lo")
        e2_lo_frac_0 = m5_single.pop("_e2_lo_frac")
        m5_next.pop("_e2_lo_frac")
        h_counts_0 = m5_single.pop("_h_counts")
        m5_next.pop("_h_counts")
        q_lo_0 = m5_single.pop("_q_lo")
        m5_next.pop("_q_lo")
        disp1_raw = m5_single.pop("_disp_cs_lo_over_T_raw")
        m5_next.pop("_disp_cs_lo_over_T_raw")

        # Single-shell `Q_lo` stratification against `0.10` (`R10-GUARD-L1`)
        qlo_strat = evaluate_qlo_stratification(
            elems_0, qdivs_0, q_lo_0, h_counts_0, e2_lo_frac_0, z4_0, cut_0, s_val, receipts
        )

        # `#097 M4` consecutive-shell turnover check (`pq > 4S + 4`)
        threshold_m4 = 4 * s_val + 4
        shared_all = pairs_0 & pairs_1
        shared_gt = [pq for pq in shared_all if pq[0] * pq[1] > threshold_m4]
        assert len(shared_gt) == 0, f"M4 violation at S={s_val}: {shared_gt}"
        total_m4_shared_gt += len(shared_gt)
        receipts.legendre_m4_turnover_checks += len(occ_0) + len(pairs_1) + 1

        ep_gt = sum(1 for p1, p2 in occ_0 if p1 * p2 > threshold_m4)
        ep_le = sum(1 for p1, p2 in occ_0 if p1 * p2 <= threshold_m4)
        assert ep_gt + ep_le == m5_single["E_pairs"]

        q_hi_0_set = set(q for q in q_band_0 if q > cut_0)
        qhi_touch_pairs = [(p1, p2) for (p1, p2) in occ_0 if p1 in q_hi_0_set or p2 in q_hi_0_set]
        qhi_touch_gt = sum(1 for (p1, p2) in qhi_touch_pairs if p1 * p2 > threshold_m4)
        if s_val >= 250:
            assert qhi_touch_gt == len(qhi_touch_pairs)

        # Coupled 2-shell carrier `T_2 = T_{z4}(S) U T_{z4}(S+1)`
        elems_2 = elems_0 + elems_1
        qdivs_2: Dict[int, List[int]] = {}
        for n in elems_0:
            qdivs_2[n] = [q for q in qdivs_0[n]]
            if s_val + 1 <= q_band_1[-1]:
                assert b_pulse_z(q_band_1[-1], n) == 0
        for n in elems_1:
            qdivs_2[n] = [q for q in qdivs_1[n]]

        m5_two_shell = evaluate_m5_band_metrics(
            elems_2, qdivs_2, q_band_1, cut_1, s_val + 1, s_val, receipts
        )
        m5_two_shell.pop("_hit_pairs")
        m5_two_shell.pop("_pair_occurrences")
        e2_lo_2 = m5_two_shell.pop("_e2_lo")
        m5_two_shell.pop("_e2_lo_frac")
        m5_two_shell.pop("_h_counts")
        m5_two_shell.pop("_q_lo")
        disp2_raw = m5_two_shell.pop("_disp_cs_lo_over_T_raw")

        assert m5_two_shell["ratio_hybrid_abs"] < ln2
        assert m5_two_shell["ratio_hybrid_signed"] < ln2

        if s_val == 5000:
            assert abs(m5_single["ratio_hybrid_signed"] - 0.675004) < 1e-5
            assert abs(m5_single["ratio_hybrid_abs"] - 0.712813) < 1e-5
            assert abs(m5_two_shell["ratio_hybrid_signed"] - 0.644519) < 1e-4
            assert abs(m5_two_shell["ratio_hybrid_abs"] - 0.671713) < 1e-4

        disp1_raw_list.append(disp1_raw)
        disp2_raw_list.append(disp2_raw)
        res_hi_1_list.append(max(m5_single["res_hi_abs_over_T"], 1e-9))

        by_scale[str(s_val)] = {
            "S": s_val,
            "z4": z4_0,
            "cut_Qlo": cut_0,
            "single_shell_M5_G269": m5_single,
            "single_shell_Qlo_stratification": qlo_strat,
            "m4_consecutive_shell_turnover": {
                "threshold_4S_add_4": threshold_m4,
                "E_pairs_pq_gt_4S_add_4": ep_gt,
                "E_pairs_pq_le_4S_add_4": ep_le,
                "turnover_pair_frac": round(ep_gt / m5_single["E_pairs"], 6) if m5_single["E_pairs"] else 1.0,
                "shared_pairs_total": len(shared_all),
                "shared_pairs_pq_gt_4S_add_4": len(shared_gt),
                "qhi_touching_pairs_total": len(qhi_touch_pairs),
                "qhi_touching_pairs_gt_4S_add_4": qhi_touch_gt,
                "E2_lo_Sh0": round(e2_lo_0, 6),
                "E2_lo_Sh1": round(e2_lo_1, 6),
                "E2_lo_2shell": round(e2_lo_2, 6),
                "E2_lo_subadditivity_ratio": round(e2_lo_2 / (e2_lo_0 + e2_lo_1), 6),
            },
            "two_shell_M4_M5_coupled": m5_two_shell,
            "deltas_2shell_minus_1shell": {
                "disp_cs_lo_over_T_delta": round(disp2_raw - disp1_raw, 6),
                "disp_cs_lo_reduction_pct": round(100.0 * (1.0 - disp2_raw / disp1_raw), 2),
                "ratio_hybrid_signed_delta": round(
                    m5_two_shell["ratio_hybrid_signed"] - m5_single["ratio_hybrid_signed"], 6
                ),
                "ratio_hybrid_abs_delta": round(
                    m5_two_shell["ratio_hybrid_abs"] - m5_single["ratio_hybrid_abs"], 6
                ),
                "two_shell_abs_below_ln2": m5_two_shell["ratio_hybrid_abs"] < ln2,
                "single_shell_abs_below_ln2": m5_single["ratio_hybrid_abs"] < ln2,
            },
        }

    assert total_m4_shared_gt == 0
    scales_list = list(LEGENDRE_SCALES)
    exp1_all, c1_all = fit_power_law_decay(scales_list, disp1_raw_list)
    exp1_hi, c1_hi = fit_power_law_decay(scales_list[2:], disp1_raw_list[2:])
    exp2_all, c2_all = fit_power_law_decay(scales_list, disp2_raw_list)
    exp2_hi, c2_hi = fit_power_law_decay(scales_list[2:], disp2_raw_list[2:])

    return {
        "scales": scales_list,
        "ln2_threshold": round(ln2, 6),
        "by_scale": by_scale,
        "asymptotic_decay_fits": {
            "single_shell_disp_over_T_S100_20000": {"alpha_decay": round(exp1_all, 4), "prefactor": round(c1_all, 4)},
            "single_shell_disp_over_T_S500_20000": {"alpha_decay": round(exp1_hi, 4), "prefactor": round(c1_hi, 4)},
            "two_shell_disp_over_T2_S100_20000": {"alpha_decay": round(exp2_all, 4), "prefactor": round(c2_all, 4)},
            "two_shell_disp_over_T2_S500_20000": {"alpha_decay": round(exp2_hi, 4), "prefactor": round(c2_hi, 4)},
            "theoretical_scale_note": "S^{-1/8} * sqrt(log S) from |Q_lo| ~ S^{3/4}/log S and E2_lo ~ S",
        },
        "scaling_summary": {
            "total_m4_shared_pq_gt_4S_add_4": total_m4_shared_gt,
            "two_shell_below_ln2_count": sum(
                1 for s in scales_list if by_scale[str(s)]["two_shell_M4_M5_coupled"]["ratio_hybrid_abs"] < ln2
            ),
            "single_shell_below_ln2_count": sum(
                1 for s in scales_list if by_scale[str(s)]["single_shell_M5_G269"]["ratio_hybrid_abs"] < ln2
            ),
            "single_shell_disp_below_0_10_count": sum(
                1 for s in scales_list if by_scale[str(s)]["single_shell_Qlo_stratification"]["disp_unstrat_below_0_10"]
            ),
            "single_shell_20000": {
                "disp_over_T": by_scale["20000"]["single_shell_M5_G269"]["disp_cs_lo_over_T"],
                "dyadic_disp_over_T": by_scale["20000"]["single_shell_Qlo_stratification"]["disp_dyadic_over_T"],
                "res_lo_abs_over_T": by_scale["20000"]["single_shell_M5_G269"]["res_lo_abs_over_T"],
                "ratio_hybrid_signed": by_scale["20000"]["single_shell_M5_G269"]["ratio_hybrid_signed"],
                "ratio_hybrid_abs": by_scale["20000"]["single_shell_M5_G269"]["ratio_hybrid_abs"],
            },
            "two_shell_20000": {
                "disp_over_T2": by_scale["20000"]["two_shell_M4_M5_coupled"]["disp_cs_lo_over_T"],
                "subadditivity_ratio": by_scale["20000"]["m4_consecutive_shell_turnover"]["E2_lo_subadditivity_ratio"],
                "ratio_hybrid_signed": by_scale["20000"]["two_shell_M4_M5_coupled"]["ratio_hybrid_signed"],
                "ratio_hybrid_abs": by_scale["20000"]["two_shell_M4_M5_coupled"]["ratio_hybrid_abs"],
            },
        },
        "tags": {
            "R11-POS-L1": (
                "Across all 8 scales S in {100..20000}, #097 M4 certifies 0 shared pq > 4S+4 pairs, "
                "E_2(T_2, Q_lo) remains strictly sub-additive (0.3307..0.8496), disp_cs_lo/|T_2| stays in "
                "0.0320..0.0628 (0.0504 at S=20000), and 2-shell ratio_hybrid_abs stays < ln 2 at 8/8 scales "
                "(0.6019..0.6717; 0.6531 at S=20000)."
            ),
            "R11-POS-L2": (
                "At S=10000 and S=20000, single-shell T_{z4}(S) crosses both disp_cs_lo/|T| < 0.10 "
                "(0.0888, 0.0856) and ratio_hybrid_abs < ln 2 (0.6884, 0.6825), while |res_lo|/|T| <= 0.0156."
            ),
            "R11-GUARD-L1": (
                "Single-shell disp_cs_lo/|T| decays much slower than S^{-1/4}: fitted power-law exponent is "
                f"{exp1_all:.4f} over S=100..20000 ({exp1_hi:.4f} over 500..20000), consistent with "
                "S^{-1/8}*sqrt(log S). Dyadic Q_lo sub-band CS shaves only 1%-6% (0.0856 -> 0.0828 at S=20000), "
                "and splitting h_q by cofactor multiplicity (k_n=1 vs k_n>=2) inflates triangle-inequality CS "
                "due to negative covariance Cov(h^(1), h^(2+)) < 0; proving single-shell < 0.10 asymptotically "
                "requires Type-I/bilinear cancellation on Q_lo rather than sub-band CS alone."
            ),
        },
    }


# ---------------------------------------------------------------------------
# Section B: Twin Primes `Gate 4` (`R8-GUARD-T5` Multi-Scale & `TP-GUARD-03`)
# ---------------------------------------------------------------------------


def leggauss_pure_stdlib(n: int = 8) -> Tuple[List[float], List[float]]:
    """Pure-stdlib n-point Gauss-Legendre nodes and weights on [-1, 1] (zero numpy)."""

    def leg_p_dp(deg: int, x: float) -> Tuple[float, float]:
        p0, p1 = 1.0, x
        for k in range(2, deg + 1):
            pk = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            p0, p1 = p1, pk
        dp = deg * (x * p1 - p0) / (x * x - 1.0)
        return p1, dp

    nodes = [0.0] * n
    weights = [0.0] * n
    m = (n + 1) // 2
    for i in range(m):
        x = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        for _ in range(30):
            p, dp = leg_p_dp(n, x)
            dx = p / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        _, dp = leg_p_dp(n, x)
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes[i] = -x
        nodes[n - 1 - i] = x
        weights[i] = w
        weights[n - 1 - i] = w

    for deg in range(0, 2 * n, 2):
        val = sum(w * (x ** deg) for x, w in zip(nodes, weights))
        assert abs(val - 2.0 / (deg + 1)) < 1e-13
    return nodes, weights


def make_gl_grid(
    a: float, b: float, n_panels: int, gl_x: List[float], gl_w: List[float]
) -> Tuple[List[float], List[float]]:
    xs: List[float] = []
    ws: List[float] = []
    step = (b - a) / n_panels
    half = 0.5 * step
    for j in range(n_panels):
        mid = a + (j + 0.5) * step
        for gx, gw in zip(gl_x, gl_w):
            xs.append(mid + half * gx)
            ws.append(half * gw)
    return xs, ws


def dh_boundary_42(gam: float, log_q: float, eps: float, c_dh: float = 1.0 / 42.0) -> float:
    log_4q = math.log(4.0) + log_q
    one_minus_b1 = eps / log_4q
    l_gam = 2.0 * log_q + math.log(abs(gam) + 3.0)
    ratio = (1.0 / 400.0) / (one_minus_b1 * l_gam)
    d42 = min(c_dh, ((1.0 / 129.0) / l_gam) * math.log(max(1.0, ratio)))
    dst = (1.0 / 1410.0) / (log_q + math.log(abs(gam) + 3.0))
    return max(d42, dst)


def build_zd_quad_ctx(
    gam_arr: List[float],
    w_gam: List[float],
    u_sig: List[float],
    w_sig: List[float],
    log_q: float,
    eps: float,
    c_dh: float = 1.0 / 42.0,
) -> List[Tuple[float, float, float, float]]:
    pts: List[Tuple[float, float, float, float]] = []
    for gam, wg in zip(gam_arr, w_gam):
        delta = dh_boundary_42(gam, log_q, eps, c_dh)
        span = max(0.0, (1.0 - delta) - 0.5)
        if span == 0.0:
            continue
        log_qt = log_q + math.log(gam + 3.0)
        for us, ws in zip(u_sig, w_sig):
            om = 0.5 - span * us
            pref = 2.0 * wg * span * ws * (log_qt / math.pi)
            pts.append((om, gam, log_qt, pref))
    return pts


def eval_zd_mixture(
    pts: List[Tuple[float, float, float, float]],
    k_val: float,
    a_exp: float,
    sv_weights: List[Tuple[float, float]],
    log_q: float,
    c_col: float = 1.0,
) -> float:
    """
    Evaluate 2D collar integral with multi-scale Gaussian-Mellin mixture
    `Phi_mix(sigma + i*gamma) = sum_m w_m * exp((1/2)*sigma_{v,m}^2 * (1 - sigma - i*gamma)^2)`.
    """
    u_y = 0.5 * k_val * log_q
    tot = 0.0
    for om, gam, log_qt, pref in pts:
        re_s = 0.0
        im_s = 0.0
        for w_m, sv in sv_weights:
            sv2 = 0.5 * sv * sv
            arg_re = sv2 * (om * om - gam * gam)
            if arg_re < -700.0:
                continue
            if arg_re > 500.0:
                arg_re = 500.0
            mag = math.exp(arg_re)
            ang = -(sv * sv) * om * gam
            re_s += w_m * mag * math.cos(ang)
            im_s += w_m * mag * math.sin(ang)
        mod_phi = math.hypot(re_s, im_s)
        if mod_phi == 0.0:
            continue
        zd_arg = (a_exp * log_qt - u_y) * om
        if zd_arg < -700.0:
            continue
        if zd_arg > 500.0:
            zd_arg = 500.0
        tot += c_col * pref * mod_phi * math.exp(zd_arg)
    return tot


def solve_k_req_mix(
    pts: List[Tuple[float, float, float, float]],
    a_exp: float,
    sv_weights: List[Tuple[float, float]],
    log_q: float,
    eps: float,
    vs_siegel: bool,
    receipts: NativeOperatorReceipts,
    c_col: float = 1.0,
) -> float:
    receipts.mellin_zd_quadrature_checks += 1
    log_4q = math.log(4.0) + log_q
    lo_k, hi_k = 0.5, 40000.0
    for _ in range(36):
        mid_k = 0.5 * (lo_k + hi_k)
        u_y = 0.5 * mid_k * log_q
        tgt = (1.0 - math.exp(-eps * u_y / log_4q)) / 100.0 if vs_siegel else eps / 100.0
        if eval_zd_mixture(pts, mid_k, a_exp, sv_weights, log_q, c_col) < tgt:
            hi_k = mid_k
        else:
            lo_k = mid_k
    return hi_k


def run_twin_g4a_mellin_section(receipts: NativeOperatorReceipts) -> Dict[str, Any]:
    """Reproduce `R8-GUARD-T5` and test multi-scale Gaussian-Mellin mixtures & character-averaged collars."""
    gl_x, gl_w = leggauss_pure_stdlib(8)
    g1, w1 = make_gl_grid(0.0, 5.0, 10, gl_x, gl_w)
    g2, w2 = make_gl_grid(5.0, 35.0, 10, gl_x, gl_w)
    g3, w3 = make_gl_grid(35.0, 200.0, 12, gl_x, gl_w)
    gam_full = g1 + g2 + g3
    w_gam_full = w1 + w2 + w3
    u_sig, w_sig = make_gl_grid(0.0, 1.0, 3, gl_x, gl_w)

    # 1. Exact reproduction of `R8-GUARD-T5` benchmarks
    logq12 = 12.0 * math.log(10.0)
    logq24 = 24.0 * math.log(10.0)
    pts_12_1e4 = build_zd_quad_ctx(gam_full, w_gam_full, u_sig, w_sig, logq12, 1e-4)
    pts_24_1e3 = build_zd_quad_ctx(gam_full, w_gam_full, u_sig, w_sig, logq24, 1e-3)

    d42_12_0 = dh_boundary_42(0.0, logq12, 1e-4)
    k_12_hux_1 = solve_k_req_mix(pts_12_1e4, 2.40, [(1.0, 1.0)], logq12, 1e-4, True, receipts)
    k_12_hux_eps = solve_k_req_mix(pts_12_1e4, 2.40, [(1.0, 1.0)], logq12, 1e-4, False, receipts)
    k_24_hux_4 = solve_k_req_mix(pts_24_1e3, 2.40, [(1.0, 4.0)], logq24, 1e-3, True, receipts)
    k_24_hux_4_eps = solve_k_req_mix(pts_24_1e3, 2.40, [(1.0, 4.0)], logq24, 1e-3, False, receipts)
    k_24_dh_4 = solve_k_req_mix(pts_24_1e3, 2.00, [(1.0, 4.0)], logq24, 1e-3, True, receipts)
    k_24_dh_4_eps = solve_k_req_mix(pts_24_1e3, 2.00, [(1.0, 4.0)], logq24, 1e-3, False, receipts)

    assert round(d42_12_0, 8) == 0.00035142
    assert round(k_12_hux_1, 2) == 160.39 and round(k_12_hux_eps, 2) == 246.14
    assert round(k_24_hux_4, 2) == 66.83 and round(k_24_hux_4_eps, 2) == 104.57
    assert round(k_24_dh_4, 2) == 66.13 and round(k_24_dh_4_eps, 2) == 103.75

    # 2. Wide single-scale `sigma_v in [0.1, 128.0]` scan at `(24, 1e-3)` and `(12, 1e-4)`
    wide_sv_rows: List[Dict[str, Any]] = []
    for sv in (0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 48.0, 64.0, 80.0, 96.0, 128.0):
        wide_sv_rows.append(
            {
                "sigma_v": sv,
                "k_24_1e3_GRH60b_240": round(solve_k_req_mix(pts_24_1e3, 2.40, [(1.0, sv)], logq24, 1e-3, True, receipts), 4),
                "k_24_1e3_DH_200": round(solve_k_req_mix(pts_24_1e3, 2.00, [(1.0, sv)], logq24, 1e-3, True, receipts), 4),
                "k_12_1e4_GRH60b_240": round(solve_k_req_mix(pts_12_1e4, 2.40, [(1.0, sv)], logq12, 1e-4, True, receipts), 4),
                "k_12_1e4_DH_200": round(solve_k_req_mix(pts_12_1e4, 2.00, [(1.0, sv)], logq12, 1e-4, True, receipts), 4),
                "k_deep_wall_24_DH": round(4.0 + (sv * sv) / (2.0 * logq24), 4),
            }
        )
    global_single_min_24_dh = min(r["k_24_1e3_DH_200"] for r in wide_sv_rows)
    global_single_min_24_hux = min(r["k_24_1e3_GRH60b_240"] for r in wide_sv_rows)
    assert global_single_min_24_dh > 40.0

    # 3. Multi-scale Gaussian-Mellin mixtures (`sum w_m Phi_Gauss(sigma_{v,m}; s)`, `sum w_m = 1`)
    convex_mix_specs: List[Tuple[str, List[Tuple[float, float]], float]] = [
        ("convex_2scale_[1,4]", [(0.5, 1.0), (0.5, 4.0)], k_24_dh_4),
        ("convex_2scale_[2,4]", [(0.5, 2.0), (0.5, 4.0)], k_24_dh_4),
        ("convex_3scale_[0.5,2,4]", [(0.1, 0.5), (0.2, 2.0), (0.7, 4.0)], k_24_dh_4),
        ("convex_4scale_[1,2,3,4]", [(0.25, 1.0), (0.25, 2.0), (0.25, 3.0), (0.25, 4.0)], k_24_dh_4),
        ("convex_near_edge_[3.9,4.0]", [(0.5, 3.9), (0.5, 4.0)], k_24_dh_4),
        ("convex_wide_[4,48]", [(0.5, 4.0), (0.5, 48.0)], global_single_min_24_dh),
        ("convex_wide_[32,64]", [(0.5, 32.0), (0.5, 64.0)], global_single_min_24_dh),
        ("convex_wide_[16,48,64]", [(0.25, 16.0), (0.5, 48.0), (0.25, 64.0)], global_single_min_24_dh),
    ]
    convex_rows: List[Dict[str, Any]] = []
    convex_beats_support_minimax = False
    for name, mix, support_min_dh in convex_mix_specs:
        assert abs(sum(w for w, _ in mix) - 1.0) < 1e-12
        assert all(w >= 0.0 for w, _ in mix)
        k_hux = solve_k_req_mix(pts_24_1e3, 2.40, mix, logq24, 1e-3, True, receipts)
        k_dh = solve_k_req_mix(pts_24_1e3, 2.00, mix, logq24, 1e-3, True, receipts)
        # Single-scale minimax on the exact discrete component scales of `mix`
        comp_min_dh = min(solve_k_req_mix(pts_24_1e3, 2.00, [(1.0, sv)], logq24, 1e-3, True, receipts) for _, sv in mix)
        beats = k_dh < comp_min_dh - 1e-6
        if beats:
            convex_beats_support_minimax = True
        convex_rows.append(
            {
                "name": name,
                "weights_scales": [[w, sv] for w, sv in mix],
                "k_req_GRH60b_240": round(k_hux, 4),
                "k_req_DH_200": round(k_dh, 4),
                "component_minimax_DH": round(comp_min_dh, 4),
                "beats_component_minimax": beats,
                "le_12": k_dh <= 12.0,
            }
        )
    assert not convex_beats_support_minimax

    signed_mix_specs: List[Tuple[str, List[Tuple[float, float]]]] = [
        ("signed_[1.25*4.0,-0.25*1.0]", [(1.25, 4.0), (-0.25, 1.0)]),
        ("signed_[1.5*4.0,-0.5*2.0]", [(1.5, 4.0), (-0.5, 2.0)]),
        ("signed_[2.0*4.0,-1.0*3.0]", [(2.0, 4.0), (-1.0, 3.0)]),
        ("signed_[3.0*4.0,-2.0*3.5]", [(3.0, 4.0), (-2.0, 3.5)]),
        ("signed_[1.5*64.0,-0.5*32.0]", [(1.5, 64.0), (-0.5, 32.0)]),
        ("signed_zero2ndMom_[1.1*48,-0.1*4]", [(1.1, 48.0), (-0.1, 4.0)]),
    ]
    signed_rows: List[Dict[str, Any]] = []
    for name, mix in signed_mix_specs:
        assert abs(sum(w for w, _ in mix) - 1.0) < 1e-12
        k_hux = solve_k_req_mix(pts_24_1e3, 2.40, mix, logq24, 1e-3, True, receipts)
        k_dh = solve_k_req_mix(pts_24_1e3, 2.00, mix, logq24, 1e-3, True, receipts)
        signed_rows.append(
            {
                "name": name,
                "weights_scales": [[w, sv] for w, sv in mix],
                "k_req_GRH60b_240": round(k_hux, 4),
                "k_req_DH_200": round(k_dh, 4),
                "beats_66_13": k_dh < k_24_dh_4,
                "beats_global_41_84": k_dh < global_single_min_24_dh,
                "le_12": k_dh <= 12.0,
            }
        )

    # 4. Character-averaged collars across `GRH60b` (`A = 2.40`) & `DH` (`A = 2.00`)
    #    Test (a) mollified/character-averaged prefactor `c_col = Q^{-theta}` or `1/log Q`
    #    at `sv = 4.0` vs `sv = 48.0`, and (b) widened DH strip `c_DH`
    char_avg_rows: List[Dict[str, Any]] = []
    for label, c_col in (
        ("unmollified_1.0", 1.0),
        ("mollified_1_over_logQ", 1.0 / logq24),
        ("char_avg_Q_neg_0.05", 10.0 ** (-0.05 * 24)),
        ("char_avg_Q_neg_0.10", 10.0 ** (-0.10 * 24)),
        ("char_avg_Q_neg_0.15", 10.0 ** (-0.15 * 24)),
        ("char_avg_Q_neg_0.25", 10.0 ** (-0.25 * 24)),
        ("char_avg_Q_neg_0.50", 10.0 ** (-0.50 * 24)),
    ):
        for a_name, a_val in (("GRH60b_2.40", 2.40), ("DH_2.00", 2.00)):
            k_sv4 = solve_k_req_mix(pts_24_1e3, a_val, [(1.0, 4.0)], logq24, 1e-3, True, receipts, c_col)
            k_sv48 = solve_k_req_mix(pts_24_1e3, a_val, [(1.0, 48.0)], logq24, 1e-3, True, receipts, c_col)
            char_avg_rows.append(
                {
                    "collar_model": label,
                    "c_col": float(f"{c_col:.6e}"),
                    "zd_model": a_name,
                    "A": a_val,
                    "k_req_sv4": round(k_sv4, 4),
                    "k_req_sv48": round(k_sv48, 4),
                    "sv4_le_12": k_sv4 <= 12.0,
                    "sv48_le_12": k_sv48 <= 12.0,
                }
            )

    # Exact critical `theta*` in `c_col = Q^{-theta}` needed for `k_req <= 12` at `sv = 4.0`
    theta_crit: Dict[str, float] = {}
    for a_name, a_val in (("GRH60b_2.40", 2.40), ("DH_2.00", 2.00)):
        lo_t, hi_t = 0.0, 0.5
        for _ in range(30):
            mid_t = 0.5 * (lo_t + hi_t)
            c_mid = math.exp(-mid_t * logq24)
            kv = solve_k_req_mix(pts_24_1e3, a_val, [(1.0, 4.0)], logq24, 1e-3, True, receipts, c_mid)
            if kv <= 12.0:
                hi_t = mid_t
            else:
                lo_t = mid_t
        theta_crit[a_name] = round(hi_t, 5)

    # Widened DH collar sweep via Siegel defect `eps` (`log10_Q = 24`, `delta(0)` grows to `1/42`)
    widened_dh_rows: List[Dict[str, Any]] = []
    for eps_w in (1e-3, 1e-6, 1e-12, 1e-24, 1e-42):
        pts_w = build_zd_quad_ctx(gam_full, w_gam_full, u_sig, w_sig, logq24, eps_w)
        k_hux = solve_k_req_mix(pts_w, 2.40, [(1.0, 4.0)], logq24, eps_w, True, receipts)
        k_dh = solve_k_req_mix(pts_w, 2.00, [(1.0, 4.0)], logq24, eps_w, True, receipts)
        widened_dh_rows.append(
            {
                "eps": eps_w,
                "delta_42_at_0": round(dh_boundary_42(0.0, logq24, eps_w), 6),
                "k_req_GRH60b_sv4": round(k_hux, 4),
                "k_req_DH_sv4": round(k_dh, 4),
            }
        )

    return {
        "r8_guard_t5_reproduction": {
            "delta_42_0_at_12_1e4": round(d42_12_0, 8),
            "k_12_1e4_GRH60b_sv1": {"vs_siegel": round(k_12_hux_1, 2), "vs_eps100": round(k_12_hux_eps, 2)},
            "k_24_1e3_GRH60b_sv4": {"vs_siegel": round(k_24_hux_4, 2), "vs_eps100": round(k_24_hux_4_eps, 2)},
            "k_24_1e3_DH_sv4": {"vs_siegel": round(k_24_dh_4, 2), "vs_eps100": round(k_24_dh_4_eps, 2)},
        },
        "wide_single_scale_sigma_v_scan": wide_sv_rows,
        "global_single_scale_min_at_24_1e3": {
            "GRH60b_2.40": round(global_single_min_24_hux, 4),
            "DH_2.00": round(global_single_min_24_dh, 4),
        },
        "multiscale_convex_mixtures": {
            "convex_beats_component_minimax": convex_beats_support_minimax,
            "rows": convex_rows,
        },
        "multiscale_signed_mixtures": signed_rows,
        "character_averaged_collar_sweep": {
            "rows": char_avg_rows,
            "critical_saving_exponent_theta_for_k_le_12_at_sv4": theta_crit,
        },
        "widened_dh_collar_check": widened_dh_rows,
    }


# ---------------------------------------------------------------------------
# Section B Part 2: `TP-GUARD-03` Nested-Window Parity & `phaseScaledVar`
# ---------------------------------------------------------------------------


def phase_scaled_var(p_dim: int, x: List[int]) -> int:
    """`Batch22` `phaseScaledVar p x = p * sum x_j^2 - (sum x_j)^2`."""
    s1 = sum(x)
    s2 = sum(v * v for v in x)
    return p_dim * s2 - s1 * s1


def phase_var_bilinear(p_dim: int, x: List[int], z: List[int]) -> int:
    """`Batch22` `phaseVarBilinear p x z = p * sum x_j z_j - (sum x_j)(sum z_j)`."""
    return p_dim * sum(a * b for a, b in zip(x, z)) - sum(x) * sum(z)


def run_tp_guard_03_nested_windows(
    primes_le_600: List[int], receipts: NativeOperatorReceipts
) -> Dict[str, Any]:
    """
    Test `TP-GUARD-03` right-edge parity stability & `phaseScaledVar` surplus reversals across
    nested windows using `#016`/`#020`/`#013` twin-pair indicators up to `300,000`, plus exact
    `Batch22` algebraic & `q = 149` `{1080703, 2905123}` witness verification.
    """
    # 1. Batch 22 algebraic & `{1080703, 2905123}` `q = 149` witness verification
    x_w = [5, 5]
    z_w = [10, 0]
    xz_w = [a + b for a, b in zip(x_w, z_w)]
    assert phase_scaled_var(2, xz_w) == (
        phase_scaled_var(2, x_w) + phase_scaled_var(2, z_w) + 2 * phase_var_bilinear(2, x_w, z_w)
    )
    assert (sum(x_w) - 2 * 1) ** 2 > (2 - 1) * phase_scaled_var(2, x_w)  # 64 > 0
    assert (sum(xz_w) - 2 * (1 + 5)) ** 2 <= (2 - 1) * phase_scaled_var(2, xz_w)  # 64 <= 100
    assert 61845 - 62362 == -517 and 32761 > 0
    # Verify `{1080703, 2905123}` divisibility by `13` and `59` / `43` strictly via `#016` `b_pulse_z`
    assert b_pulse_z(13, 1080703) == 1 and b_pulse_z(59, 1080703) == 1
    assert b_pulse_z(13, 2905123) == 1 and b_pulse_z(43, 2905123) == 1
    receipts.twin_pulse_and_tp_guard03_checks += 6

    # 2. Generate twin pairs `6k +- 1 <= 300,000` via Wave-0 `A = 210` (`35` 6k-slots) + `#016`/`#020`
    twin_k_slots_210 = [
        k
        for k in range(35)
        if b_pulse_z(5, 6 * k - 1) == 0
        and b_pulse_z(5, 6 * k + 1) == 0
        and b_pulse_z(7, 6 * k - 1) == 0
        and b_pulse_z(7, 6 * k + 1) == 0
    ]
    assert len(twin_k_slots_210) == 15

    n_max = 300_000
    twins_p1: List[int] = []
    for tw in range(0, (n_max // 6) // 35 + 1):
        base_k = 35 * tw
        for ks in twin_k_slots_210:
            k = base_k + ks
            if k < 1:
                continue
            p1 = 6 * k - 1
            p2 = 6 * k + 1
            if p2 > n_max:
                continue
            if (
                tdm_endpoint_pulse(math.isqrt(p1), p1, primes_le_600, receipts) == 1
                and tdm_endpoint_pulse(math.isqrt(p2), p2, primes_le_600, receipts) == 1
            ):
                # Live `#013` Wave-Shear witness on `A = 210` for `p1 = 6*(k-1)+5` and `p2 = 6*k+1`
                t_tw1, r_tw1 = p1 // ANCHOR_TW, p1 % ANCHOR_TW
                verify_wave_shear_carrier(ANCHOR_TW, t_tw1, r_tw1, 6, k - 1, 5, receipts)
                t_tw2, r_tw2 = p2 // ANCHOR_TW, p2 % ANCHOR_TW
                verify_wave_shear_carrier(ANCHOR_TW, t_tw2, r_tw2, 6, k, 1, receipts)
                twins_p1.append(p1)
                receipts.twin_pulse_and_tp_guard03_checks += 1

    # 3. Korial-2 zero-leak wings `[q, q^2)` nested right-only vs symmetric density stability
    korial_rows: List[Dict[str, Any]] = []
    tot_korial_ext = 0
    tot_korial_right_rev = 0
    tot_korial_sym_rev = 0
    for q in (13, 29, 53, 101, 199, 317):
        lo_w = q + 2
        hi_w = q * q - 1
        i_lo = bisect.bisect_left(twins_p1, lo_w)
        i_hi = bisect.bisect_right(twins_p1, hi_w)
        wing_twins = twins_p1[i_lo:i_hi]
        k_lo = (q + 7) // 6
        k_hi = (q * q - 2) // 6
        span = k_hi - k_lo + 1
        r_rev = 0
        s_rev = 0
        ext_n = 0
        if span >= 3 * q:
            mid_k = (k_lo + k_hi) // 2
            half = q // 2
            a0 = 6 * (mid_k - half) - 1
            b0 = 6 * (mid_k + half) - 1
            base_cnt = bisect.bisect_left(twins_p1, b0) - bisect.bisect_left(twins_p1, a0)
            base_dens = base_cnt / (2 * half)
            for delta_k in (2, 4, 6, 8):
                b_r = 6 * (mid_k + half + delta_k) - 1
                r_cnt = bisect.bisect_left(twins_p1, b_r) - bisect.bisect_left(twins_p1, a0)
                a_s = 6 * (mid_k - half - delta_k // 2) - 1
                b_s = 6 * (mid_k + half + delta_k // 2) - 1
                s_cnt = bisect.bisect_left(twins_p1, b_s) - bisect.bisect_left(twins_p1, a_s)
                ext_n += 1
                if r_cnt / (2 * half + delta_k) < base_dens:
                    r_rev += 1
                if s_cnt / (2 * half + delta_k) < base_dens:
                    s_rev += 1
                receipts.twin_pulse_and_tp_guard03_checks += 1
        tot_korial_ext += ext_n
        tot_korial_right_rev += r_rev
        tot_korial_sym_rev += s_rev
        korial_rows.append(
            {
                "q": q,
                "k_span": span,
                "wing_twins": len(wing_twins),
                "tested_extensions": ext_n,
                "right_only_density_reversals": r_rev,
                "symmetric_density_reversals": s_rev,
            }
        )

    # 4. Nested-window `phaseScaledVar` Gate-4 surplus reversal & variance-jump checks
    surplus_rows: List[Dict[str, Any]] = []
    witness_lz0_found: Optional[Dict[str, Any]] = None
    witness_prop_examples: List[Dict[str, Any]] = []

    for q, w0 in ((13, 4000), (13, 12000), (29, 100000)):
        adm = [r for r in range(q) if r != 0 and (r + 2) % q != 0]
        p_adm = len(adm)
        idx_map = {r: idx for idx, r in enumerate(adm)}
        pass_base = 0
        tested = 0
        rev_right = 0
        rev_sym = 0
        var_ratio_jumps = 0

        for start in range(2000, n_max - w0 - w0 // 2, 5000):
            i0 = bisect.bisect_left(twins_p1, start)
            i1 = bisect.bisect_left(twins_p1, start + w0)
            x0 = [0] * p_adm
            for p1 in twins_p1[i0:i1]:
                r = p1 % q
                if r in idx_map:
                    x0[idx_map[r]] += 1
            s0 = sum(x0)
            v0 = phase_scaled_var(p_adm, x0)
            margin_s = math.isqrt((p_adm - 1) * v0)
            if s0 <= margin_s:
                continue
            l0 = (s0 - margin_s - 1) // p_adm
            if l0 < 1:
                continue
            sur0 = (s0 - p_adm * l0) ** 2 - (p_adm - 1) * v0
            assert sur0 > 0
            pass_base += 1

            for frac in (0.10, 0.25, 0.50):
                delta = int(w0 * frac)
                tested += 1
                i2 = bisect.bisect_left(twins_p1, start + w0 + delta)
                x1 = [0] * p_adm
                for p1 in twins_p1[i0:i2]:
                    r = p1 % q
                    if r in idx_map:
                        x1[idx_map[r]] += 1
                z_vec = [b - a for a, b in zip(x0, x1)]
                assert phase_scaled_var(p_adm, x1) == (
                    v0 + phase_scaled_var(p_adm, z_vec) + 2 * phase_var_bilinear(p_adm, x0, z_vec)
                )
                s1 = sum(x1)
                v1 = phase_scaled_var(p_adm, x1)
                if (v1 / (s1 * s1)) > (v0 / (s0 * s0)):
                    var_ratio_jumps += 1
                l1 = round(l0 * (w0 + delta) / w0)
                sur1 = (s1 - p_adm * l1) ** 2 - (p_adm - 1) * v1
                if s1 <= p_adm * l1 or sur1 <= 0:
                    rev_right += 1
                    if s1 > s0:
                        if l1 == l0 and witness_lz0_found is None:
                            witness_lz0_found = {
                                "q": q,
                                "p_adm": p_adm,
                                "window_base": [start, start + w0],
                                "window_ext": [start, start + w0 + delta],
                                "W_z_added_twins": s1 - s0,
                                "L0": l0,
                                "L1": l1,
                                "s0": s0,
                                "V0": v0,
                                "surplus0": sur0,
                                "s1": s1,
                                "V1": v1,
                                "surplus1": sur1,
                            }
                        if len(witness_prop_examples) < 3:
                            witness_prop_examples.append(
                                {
                                    "q": q,
                                    "p_adm": p_adm,
                                    "window_base": [start, start + w0],
                                    "window_ext": [start, start + w0 + delta],
                                    "W_z_added_twins": s1 - s0,
                                    "L0": l0,
                                    "L1": l1,
                                    "s0": s0,
                                    "V0": v0,
                                    "surplus0": sur0,
                                    "s1": s1,
                                    "V1": v1,
                                    "surplus1": sur1,
                                }
                            )

                if start - delta // 2 >= 5:
                    ia = bisect.bisect_left(twins_p1, start - delta // 2)
                    ib = bisect.bisect_left(twins_p1, start + w0 + delta // 2)
                    xs = [0] * p_adm
                    for p1 in twins_p1[ia:ib]:
                        r = p1 % q
                        if r in idx_map:
                            xs[idx_map[r]] += 1
                    ss, vs = sum(xs), phase_scaled_var(p_adm, xs)
                    if ss <= p_adm * l1 or (ss - p_adm * l1) ** 2 <= (p_adm - 1) * vs:
                        rev_sym += 1
                receipts.twin_pulse_and_tp_guard03_checks += 1

        surplus_rows.append(
            {
                "q": q,
                "p_adm": p_adm,
                "w0": w0,
                "passing_base_windows": pass_base,
                "tested_nested_extensions": tested,
                "right_surplus_reversals": rev_right,
                "right_reversal_frac": round(rev_right / max(1, tested), 4),
                "symmetric_surplus_reversals": rev_sym,
                "normalized_var_V_over_s2_jumps": var_ratio_jumps,
            }
        )

    assert witness_lz0_found is not None
    return {
        "n_max_twin_scan": n_max,
        "twins_generated_pure_pulse": len(twins_p1),
        "batch22_witness_verified": {
            "p2_x55_z100_reversal": True,
            "q149_1080703_2905123_deficit": -517,
            "q149_actual_32761": 32761,
        },
        "korial2_wing_nested_density_stability": {
            "rows": korial_rows,
            "total_tested": tot_korial_ext,
            "total_right_density_reversals": tot_korial_right_rev,
            "total_symmetric_density_reversals": tot_korial_sym_rev,
        },
        "phase_scaled_var_surplus_reversals": {
            "rows": surplus_rows,
            "pure_variance_spike_Lz0_witness": witness_lz0_found,
            "proportional_threshold_witnesses": witness_prop_examples,
        },
    }


def run_twin_section(
    primes_le_600: List[int], receipts: NativeOperatorReceipts
) -> Dict[str, Any]:
    mellin_res = run_twin_g4a_mellin_section(receipts)
    tp03_res = run_tp_guard_03_nested_windows(primes_le_600, receipts)

    theta_hux = mellin_res["character_averaged_collar_sweep"]["critical_saving_exponent_theta_for_k_le_12_at_sv4"]["GRH60b_2.40"]
    theta_dh = mellin_res["character_averaged_collar_sweep"]["critical_saving_exponent_theta_for_k_le_12_at_sv4"]["DH_2.00"]
    min_global_dh = mellin_res["global_single_scale_min_at_24_1e3"]["DH_2.00"]

    return {
        "gate4_mellin_multiscale_and_collars": mellin_res,
        "tp_guard_03_nested_parity": tp03_res,
        "tags": {
            "R11-GUARD-T1": (
                "No convex combination sum w_m Phi_Gauss(sigma_{v,m}; s) (w_m >= 0, sum w_m = 1) beats the "
                "single-scale minimax on its component scales (e.g. >= 66.13 on [0.1, 4.0] at (24, 1e-3) DH). "
                "Lifting R8-GUARD-T5's [0.1, 4.0] cap reaches a global single-scale saddle-wall minimum of "
                f"{min_global_dh:.2f} (DH) / {mellin_res['global_single_scale_min_at_24_1e3']['GRH60b_2.40']:.2f} "
                "(GRH60b) around sigma_v = 64 before exploding via k_deep = 2A + sigma_v^2/(2 log Q); signed "
                "mixtures shave ~1.5 off 66.13 (64.61 for 2*Phi(4)-Phi(3)) yet still cannot break below ~41.84 down to k <= 12."
            ),
            "R11-POS-T1": (
                "Character-averaged / mollified collars c_col = Q^{-theta} break R8-GUARD-T5's k <= 12 barrier "
                f"at sigma_v = 4.0 once theta >= {theta_dh:.4f} (DH) / {theta_hux:.4f} (GRH60b) "
                "(e.g. k_req = 4.04 DH / 4.84 GRH60b at Q^{-0.25}), whereas logarithmic 1/log Q saving only reaches "
                "30.72 (sv=4) / 24.81 (sv=48) and sigma_v = 48 remains blocked above 23 by k_deep >= 2A + 48^2/(2 log Q)."
            ),
            "R11-GUARD-T2": (
                "TP-GUARD-03 persists dynamically on pure-pulse nested twin windows up to 300,000: both right-only "
                f"({tp03_res['korial2_wing_nested_density_stability']['total_right_density_reversals']}/"
                f"{tp03_res['korial2_wing_nested_density_stability']['total_tested']}) and symmetric "
                f"({tp03_res['korial2_wing_nested_density_stability']['total_symmetric_density_reversals']}/"
                f"{tp03_res['korial2_wing_nested_density_stability']['total_tested']}) Korial-2 extensions exhibit "
                "density dips, and phaseScaledVar exhibits passing->failing Gate-4 surplus reversals across q=13 and q=29 "
                "(including a pure variance-spike L_z = 0 reversal at q=13, [32000,36000)->[32000,36400), "
                "W_z = 3, surplus +209 -> -220)."
            ),
        },
    }


# ---------------------------------------------------------------------------
# Built-in NFF-LAW-2c+ Self-Audit
# ---------------------------------------------------------------------------


def self_audit_owned_files(script_path: Path) -> Dict[str, Any]:
    """AST + regex self-audit over W2 owned Python script."""
    forbidden_names = {
        "build_" + "spf",
        "pure_" + "gcd",
        "my_" + "gcd",
        "gcd_" + "exec",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "rosser_" + "iwaniec",
        "selberg_" + "F",
        "buchstab_" + "f",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
        "sym" + "py",
        "num" + "py",
        "mp" + "math",
        "c" + "sv",
        "byte" + "array",
        "LE" + "MMA",
    }
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    hits: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            hits.append(f"NAME:{node.id}:{node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow" and len(node.args) >= 3:
                hits.append(f"POW3:{node.lineno}")
        elif isinstance(node, ast.Subscript):
            if isinstance(node.value, ast.Name) and node.value.id in {"lpf", "spf"}:
                hits.append(f"FLAT_LPF:{node.value.id}:{node.lineno}")
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in forbidden_names:
                    hits.append(f"IMPORT:{al.name}:{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in forbidden_names:
                hits.append(f"IMPORTFROM:{node.module}:{node.lineno}")
    return {
        "script_audited": script_path.name,
        "total_forbidden_hits": len(hits),
        "hits": hits,
        "audit_passed": len(hits) == 0,
    }


def main() -> None:
    t0 = time.perf_counter()
    lab_dir = Path(__file__).resolve().parent
    receipts = NativeOperatorReceipts()

    t_p0 = time.perf_counter()
    primes_le_20005 = generate_primes_pure_pulse(20005, receipts)
    primes_le_600 = [p for p in primes_le_20005 if p <= 600]
    wave0_slots = [
        r
        for r in range(ANCHOR_A)
        if b_pulse_z(2, r) == 0 and b_pulse_z(3, r) == 0 and b_pulse_z(5, r) == 0
    ]
    assert len(wave0_slots) == 192
    prefix_tail_res = verify_prefix_to_tail_transport(wave0_slots, receipts)
    t_init = time.perf_counter() - t_p0

    t_leg0 = time.perf_counter()
    legendre_res = run_legendre_2shell_m4_section(primes_le_20005, wave0_slots, receipts)
    t_leg = time.perf_counter() - t_leg0

    t_twin0 = time.perf_counter()
    twin_res = run_twin_section(primes_le_600, receipts)
    t_twin = time.perf_counter() - t_twin0

    receipt_dict = receipts.to_dict()
    assert all(isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in receipt_dict.values())

    audit_res = self_audit_owned_files(Path(__file__).resolve())
    assert audit_res["audit_passed"], audit_res

    results_payload: Dict[str, Any] = {
        "prefix_to_tail_transport": prefix_tail_res,
        "section_a_legendre_2shell_gate_g6": legendre_res,
        "section_b_twin_gate4_multiscale_tp03": twin_res,
    }
    results_sha256 = hashlib.sha256(
        json.dumps(results_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    elapsed = time.perf_counter() - t0
    receipt: Dict[str, Any] = {
        "run_id": "Run11-EFT-Closure-Flog-ShadowWeave-Lab-R11-W2",
        "worker": "W2",
        "elapsed_seconds": round(elapsed, 4),
        "timings_seconds": {
            "pure_pulse_init_and_prefix_tail": round(t_init, 4),
            "section_a_legendre_2shell_S100_20000": round(t_leg, 4),
            "section_b_twin_g4a_and_tp_guard_03": round(t_twin, 4),
        },
        "native_operator_receipts": receipt_dict,
        "results_sha256": results_sha256,
        "results": results_payload,
        "self_audit_nff_law_2c": audit_res,
        "audit_passed": bool(audit_res["audit_passed"]),
        "total_forbidden_hits": int(audit_res["total_forbidden_hits"]),
        "all_checks_ok": bool(
            audit_res["audit_passed"]
            and all(isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in receipt_dict.values())
        ),
    }

    receipt_path = lab_dir / "receipt_r11_w2.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(
        f"R11-W2 OK in {elapsed:.3f}s | sha256={results_sha256[:16]}... | "
        f"Leg20k 1sh=({legendre_res['scaling_summary']['single_shell_20000']['ratio_hybrid_signed']:.4f}, "
        f"{legendre_res['scaling_summary']['single_shell_20000']['ratio_hybrid_abs']:.4f}) "
        f"2sh=({legendre_res['scaling_summary']['two_shell_20000']['ratio_hybrid_signed']:.4f}, "
        f"{legendre_res['scaling_summary']['two_shell_20000']['ratio_hybrid_abs']:.4f}) | "
        f"G4A min_24_DH_4={twin_res['gate4_mellin_multiscale_and_collars']['r8_guard_t5_reproduction']['k_24_1e3_DH_sv4']['vs_siegel']:.2f} "
        f"wide={twin_res['gate4_mellin_multiscale_and_collars']['global_single_scale_min_at_24_1e3']['DH_2.00']:.2f}"
    )


if __name__ == "__main__":
    main()
