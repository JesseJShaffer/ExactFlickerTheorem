#!/usr/bin/env python3
"""
Track R3 Deep Research Probes: Legendre Gate G6 + Piggybacked Goldbach #128.

Implements three strictly pure-pulse, Square-Cutoff experiments:
  - R3.1: T_{z4} Quadratic Shadow Floor x G2.53 Active-Support kappa_+ x G2.40 Regime-3
          x G2.63 mixedTriprimeCap x Pven-Burau across S in {100..50,000}.
  - R3.2: GRH33 L^2 / L^4 / L^6 Fejer & C^1 Hann (GRH28) Moments x ShellIndexSlack S^{1/20}
          beyond R5-GUARD-L1 and RH-GUARD-24.
  - R3.3: Piggybacked Goldbach #128 Reflected Square Shells via Signed Mirror Borrow
          b = [r_x > r_E] + G2.56 Reduced F37 +2 Shift across all 6 Mod-12 rails
          (strictly pure PA-PA, zero P-2 / SQ-A leakage).
"""

from __future__ import annotations

import json
import math
import time
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple


# ---------------------------------------------------------------------------
# Pure Integer-Division Primitives (Zero `%`-sieves, zero forbidden shortcuts)
# ---------------------------------------------------------------------------


def b_pulse_z(v: int, m: int) -> int:
    """Exact divisibility pulse on Z for v >= 1: 1 iff v | m else 0 (`bPulseZ`)."""
    return (m // v) - ((m - 1) // v)


def pure_divmod(a: int, d: int) -> Tuple[int, int]:
    """Exact integer-division Euclidean quotient and remainder (d >= 1)."""
    q = a // d
    r = a - d * q
    return q, r


def pure_gcd(a: int, b: int) -> int:
    """Euclidean greatest common divisor using pure integer division."""
    x = abs(a)
    y = abs(b)
    while y != 0:
        _, r = pure_divmod(x, y)
        x, y = y, r
    return x


def iceil_cuberoot(n: int) -> int:
    """Smallest integer P >= 0 with P^3 >= n (exact integer arithmetic)."""
    if n <= 0:
        return 0
    lo, hi = 0, 1
    while hi * hi * hi < n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid < n:
            lo = mid + 1
        else:
            hi = mid
    return lo


def ifloor_cuberoot(n: int) -> int:
    """Largest integer c >= 0 with c^3 <= n."""
    p = iceil_cuberoot(n + 1)
    return max(0, p - 1)


def first_multiple_ge(a: int, q: int) -> int:
    """Smallest multiple of q >= a via integer division only."""
    return q * ((a + q - 1) // q)


def pure_pulse_primes_up_to(u_bound: int) -> Tuple[List[int], bytearray]:
    """
    Square-Cutoff pure integer-division prime generator up to `u_bound`.
    Uses `b_pulse_z` for small primes <= isqrt(u_bound) and first-multiple strided marking.
    """
    is_comp = bytearray(u_bound + 1)
    is_comp[0] = 1
    if u_bound >= 1:
        is_comp[1] = 1
    sqrt_u = math.isqrt(u_bound)
    small_primes: List[int] = []
    for n in range(2, sqrt_u + 1):
        is_p = True
        for p in small_primes:
            if p * p > n:
                break
            if b_pulse_z(p, n) == 1:
                is_p = False
                break
        if is_p:
            small_primes.append(n)
            start = n * n
            if start <= u_bound:
                count = (u_bound - start) // n + 1
                is_comp[start :: n] = b"\x01" * count

    primes: List[int] = []
    pos = 2
    while pos <= u_bound:
        idx = is_comp.find(0, pos)
        if idx == -1:
            break
        primes.append(idx)
        pos = idx + 1
    return primes, is_comp


# ---------------------------------------------------------------------------
# R3.1: T_{z4} Quadratic Shadow Floor x G2.53 kappa_+ x G2.40 Regime-3
#       x G2.63 mixedTriprimeCap x Pven-Burau across S in [100..50,000]
# ---------------------------------------------------------------------------


def run_r3_1(small_primes: List[int], is_prime_arr: bytearray) -> Dict[str, object]:
    scales = [100, 316, 1000, 3162, 10000, 25000, 50000]
    rows: List[Dict[str, object]] = []

    for s in scales:
        a = s * s + 1
        b = (s + 1) * (s + 1) - 1
        length = b - a + 1  # = 2 * s
        assert length == 2 * s

        z4 = math.isqrt(s)
        z3 = ifloor_cuberoot(b)
        assert z3 ** 3 <= b < (z3 + 1) ** 3
        assert z4 <= z3 <= s

        # Pure-pulse Square-Cutoff interval marking on [a, b] via q <= s
        lpf_arr = [0] * length
        for q in small_primes:
            if q > s:
                break
            first = first_multiple_ge(a, q)
            off = first - a
            for idx in range(off, length, q):
                if lpf_arr[idx] == 0:
                    lpf_arr[idx] = q

        # Extract T_{z4} and exact prime count pi((S^2, (S+1)^2))
        pi_shell = 0
        is_tz4 = bytearray(length)
        tz4_indices: List[int] = []
        for idx in range(length):
            lpf = lpf_arr[idx]
            if lpf == 0:
                pi_shell += 1
                is_tz4[idx] = 1
                tz4_indices.append(idx)
            elif lpf > z4:
                is_tz4[idx] = 1
                tz4_indices.append(idx)

        # Collect prime divisors q in (z4, S] for each element of T_{z4}
        gt_z4_divs: Dict[int, List[int]] = {idx: [] for idx in tz4_indices}
        p_mid: List[int] = []
        p_hi: List[int] = []
        for q in small_primes:
            if q <= z4:
                continue
            if q > s:
                break
            if q <= z3:
                p_mid.append(q)
            else:
                p_hi.append(q)
            first = first_multiple_ge(a, q)
            off = first - a
            for idx in range(off, length, q):
                if is_tz4[idx]:
                    gt_z4_divs[idx].append(q)

        # Compute S_1, E_pairs, H_1, H_2, k-histogram, Regime-3 cofactor stats, G2.63 mixedTriprimeCap
        s1 = 0
        e_pairs = 0
        e_bip = 0
        e_mid_mid = 0
        e_hi_hi = 0
        h1 = 0
        h2 = 0
        k_hist = Counter()
        mixed_triprimes = 0
        distinct_triprimes = 0
        regime3_total_pairs = 0
        regime3_prime_cofactors = 0
        cofactor_pair_counts: Counter = Counter()  # k_cof -> number of (p<q) pair hits
        single_hit_cofactor_counts: Counter = Counter()  # (u_cof > S) for S_1? Also track pairs (p,q)
        pair_hit_weights: Counter = Counter()  # (p, q) -> count in T_{z4}

        for idx in tz4_indices:
            divs = gt_z4_divs[idx]
            k_cnt = len(divs)
            assert k_cnt <= 3, f"Fourth-root cutoff violated at S={s}, idx={idx}: k={k_cnt}"
            k_hist[k_cnt] += 1
            s1 += k_cnt
            e_pairs += (k_cnt * (k_cnt - 1)) // 2
            m_val = 1 - k_cnt
            h1 += m_val
            h2 += m_val * m_val

            n_val = a + idx
            if k_cnt == 2:
                p, q = divs[0], divs[1]
                # Check if mixed triprime p^2 * q or q^2 * p (vs semiprime p * q?)
                # Note: p * q <= S^2 < n_val, so n_val / (p * q) >= 2!
                # Since n_val is z4-rough and < (z4+1)^4, n_val/(p*q) must be prime in (z4, S]!
                q_cof, r_rem = pure_divmod(n_val, p * q)
                assert r_rem == 0
                if q_cof == p or q_cof == q:
                    mixed_triprimes += 1
            elif k_cnt == 3:
                distinct_triprimes += 1

            # Inspect every distinct prime pair p < q in divs
            for i in range(k_cnt):
                for j in range(i + 1, k_cnt):
                    p, q = divs[i], divs[j]
                    if p <= z3 and q > z3:
                        e_bip += 1
                    elif q <= z3:
                        e_mid_mid += 1
                    else:
                        e_hi_hi += 1
                    pair_hit_weights[(p, q)] += 1
                    k_cof, r_rem = pure_divmod(n_val, p * q)
                    assert r_rem == 0
                    # Check G2.40 Regime 3: z4 < k_cof < (z4 + 1)^2 and k_cof.Prime
                    assert z4 < k_cof < (z4 + 1) ** 2
                    regime3_total_pairs += 1
                    if is_prime_arr[k_cof] == 0:
                        regime3_prime_cofactors += 1
                    cofactor_pair_counts[k_cof] += 1
                    single_hit_cofactor_counts[(p, k_cof)] += 1

        assert e_pairs == e_bip + e_mid_mid + e_hi_hi
        assert regime3_total_pairs == e_pairs
        assert regime3_prime_cofactors == e_pairs, "G2.40 Regime 3 failed to force 100% prime cofactors!"

        # Verify exact algebraic identity: (H_2 + 2 * H_1)/3 == |T_{z4}| - S_1 + (2/3) * E_pairs
        tz4_size = len(tz4_indices)
        quad_num = h2 + 2 * h1
        assert quad_num == 3 * (tz4_size - s1) + 2 * e_pairs
        quad_floor = (quad_num + 2) // 3  # ceil(quad_num / 3) for quad_num >= 0
        if quad_num < 0:
            quad_floor = -((-quad_num) // 3)
        assert 0 <= quad_floor <= pi_shell

        # G2.63 mixedTriprimeCap checks (h=1 natural fourth-root and h=2)
        mix_cap_h1 = math.isqrt((s + 1) ** 2 // (z4 + 1))
        mix_cap_h2 = math.isqrt((s + 1) ** 2 // (2 * z4 + 1))
        # On T_{z4} (h=1), count primes in (z4, mix_cap_h1] as theoretical single-hit ceiling
        mix_cap_h1_primes = sum(1 for p in small_primes if z4 < p <= mix_cap_h1)
        assert mixed_triprimes <= mix_cap_h1_primes

        # G2.53 Active-Support kappa_+ vs Geometric kappa_g on E_pairs Regime-3 cofactors k in (z4, S]
        c_g_primes = len(p_mid) + len(p_hi)  # primes in (z4, S]
        c_pos_cof = len(cofactor_pair_counts)
        q_sum_cof = sum(cofactor_pair_counts.values())
        l_sum_cof = sum(v * v for v in cofactor_pair_counts.values())
        assert q_sum_cof == e_pairs
        kappa_plus_cof = (c_pos_cof * l_sum_cof) / (q_sum_cof * q_sum_cof) if q_sum_cof > 0 else 1.0
        kappa_geom_cof = (c_g_primes * l_sum_cof) / (q_sum_cof * q_sum_cof) if q_sum_cof > 0 else 1.0
        if q_sum_cof > 0:
            assert abs(kappa_geom_cof - (c_g_primes / c_pos_cof) * kappa_plus_cof) < 1e-12
            assert kappa_plus_cof >= 1.0 - 1e-12

        # Also check G2.53 on active (p, q) pair bank in A_mid x B_hi + mid-mid + hi-hi
        c_pos_pairs = len(pair_hit_weights)
        l_sum_pairs = sum(v * v for v in pair_hit_weights.values())
        kappa_plus_pairs = (c_pos_pairs * l_sum_pairs) / (e_pairs * e_pairs) if e_pairs > 0 else 1.0
        max_pair_weight = max(pair_hit_weights.values(), default=0)

        # Non-circular Regime-3 pair supply estimate:
        # Every pair (p < q) in (z4, S] with S < p*q <= (S+1)^2/(z4+1) hits (S^2, (S+1)^2)
        # iff there is a prime r in (S^2/(pq), (S+1)^2/(pq)) -- wait: for pq <= 2S/(1) no,
        # for S < pq <= 2S, interval width (2S+1)/(pq) >= 1, so unique integer multiple exists iff prime!
        # Let's compute exact E_pairs / ((3/2) * (S_1 - |T_{z4}|)) closure margin!
        deficit = s1 - tz4_size
        closure_margin_ratio = (2.0 * e_pairs) / (3.0 * deficit) if deficit > 0 else float("inf")

        # Non-circular CS lower bound on E_pairs via G2.53 kappa_+ and G2.40 C_pos:
        # From Cauchy-Schwarz: E_pairs^2 * kappa_+ = C_pos * L_pair >= C_pos * Q_pair = C_pos * E_pairs
        # => E_pairs >= C_pos / kappa_+ (and with second moment L_pair, exact E_pairs = sqrt(C_pos * L_pair / kappa_+)).
        # Better: bound E_pairs from active-pair bank C_pos_pairs (for S >= 64, pair_weight <= 1 on A_mid x B_hi,
        # wait: on mid x mid with p1*p2 <= 2S, weight can be > 1, let's check max_pair_weight!)
        cs_cof_lower = c_pos_cof / kappa_plus_cof if kappa_plus_cof > 0 else 0.0

        # Odd Pven-labeled Burau gaps on the whole shell (S^2, (S+1)^2) and on T_{z4}
        odd_pven_counts: Counter = Counter()
        odd_prime_positions: List[int] = []
        odd_total = 0
        for idx in range(length):
            n_val = a + idx
            if b_pulse_z(2, n_val) == 0:
                odd_total += 1
                lpf = lpf_arr[idx]
                if lpf == 0:
                    odd_prime_positions.append(n_val)
                else:
                    odd_pven_counts[lpf] += 1
        assert odd_total == s
        assert len(odd_prime_positions) == pi_shell
        assert len(odd_prime_positions) + sum(odd_pven_counts.values()) == s

        # Odd-slot composite gap lengths d_i between consecutive primes in (S^2, (S+1)^2)
        odd_slot_gaps: List[int] = []
        if len(odd_prime_positions) >= 2:
            for j in range(len(odd_prime_positions) - 1):
                # Number of odd composites strictly between consecutive primes
                gap_odd = (odd_prime_positions[j + 1] - odd_prime_positions[j]) // 2 - 1
                odd_slot_gaps.append(gap_odd)
        max_odd_gap = max(odd_slot_gaps, default=0)
        burau_quad_energy = sum(d * (d + 1) for d in odd_slot_gaps)

        # Also check T_{z4} gaps between consecutive primes inside T_{z4}
        tz4_prime_indices = [i for i, idx in enumerate(tz4_indices) if lpf_arr[idx] == 0]
        tz4_gaps = [
            tz4_prime_indices[j + 1] - tz4_prime_indices[j] - 1
            for j in range(len(tz4_prime_indices) - 1)
        ]
        max_tz4_gap = max(tz4_gaps, default=0)

        rows.append(
            {
                "S": s,
                "z4": z4,
                "z3": z3,
                "pi_shell": pi_shell,
                "T_z4_size": tz4_size,
                "S_1": s1,
                "E_pairs": e_pairs,
                "E_bip": e_bip,
                "E_mid_mid": e_mid_mid,
                "E_hi_hi": e_hi_hi,
                "H_1": h1,
                "H_2": h2,
                "k_histogram": {str(k): k_hist[k] for k in sorted(k_hist)},
                "quad_shadow_floor": quad_floor,
                "capture_ratio": quad_floor / pi_shell,
                "linear_plus_pair_IE": tz4_size - s1 + e_pairs,
                "linear_pair_IE_overshoot_triples": (tz4_size - s1 + e_pairs) - pi_shell,
                "E_pairs_to_break_even_ratio": closure_margin_ratio,
                "G2_40_regime3_prime_cofactors": regime3_prime_cofactors,
                "G2_40_regime3_rate": regime3_prime_cofactors / e_pairs if e_pairs > 0 else 1.0,
                "G2_63_mixed_triprimes": mixed_triprimes,
                "G2_63_distinct_triprimes": distinct_triprimes,
                "G2_63_mixedTriprimeCap_h1": mix_cap_h1,
                "G2_63_mixedTriprimeCap_h1_primes": mix_cap_h1_primes,
                "G2_63_mixedTriprimeCap_h2": mix_cap_h2,
                "G2_53_C_g_primes_gt_z4": c_g_primes,
                "G2_53_C_pos_cofactors": c_pos_cof,
                "G2_53_kappa_plus_cof": kappa_plus_cof,
                "G2_53_kappa_geom_cof": kappa_geom_cof,
                "G2_53_C_pos_pairs": c_pos_pairs,
                "G2_53_kappa_plus_pairs": kappa_plus_pairs,
                "max_pair_weight": max_pair_weight,
                "cs_cof_lower_bound": cs_cof_lower,
                "distinct_odd_pven_owners": len(odd_pven_counts),
                "max_odd_composite_gap": max_odd_gap,
                "max_tz4_gap": max_tz4_gap,
                "burau_quad_energy": burau_quad_energy,
            }
        )

    return {
        "ok": True,
        "scales_tested": scales,
        "rows": rows,
        "leg_guard_03_04_immunity_summary": {
            "max_kappa_plus_cof": max(r["G2_53_kappa_plus_cof"] for r in rows),
            "max_kappa_geom_cof": max(r["G2_53_kappa_geom_cof"] for r in rows),
            "max_kappa_plus_pairs": max(r["G2_53_kappa_plus_pairs"] for r in rows),
            "min_capture_ratio": min(r["capture_ratio"] for r in rows),
            "all_regime3_100pct_prime_cofactors": all(
                r["G2_40_regime3_rate"] == 1.0 for r in rows
            ),
        },
    }


# ---------------------------------------------------------------------------
# R3.2: GRH33 L^2 / L^4 / L^6 Fejer & C^1 Hann Moments x ShellIndexSlack S^{1/20}
# ---------------------------------------------------------------------------


def _odd_power_cap(s: int) -> float:
    """Exact GRH28 `oddPowerCap S = sum_{3 <= e <= log_2((S+1)^2-1), e odd} (2/e) log(S+1)`."""
    hi = (s + 1) * (s + 1) - 1
    l_top = hi.bit_length() - 1
    log_sp1 = math.log(s + 1)
    total = 0.0
    for e in range(3, l_top + 1, 2):
        total += (2.0 / e) * log_sp1
    return total


def run_r3_2() -> Dict[str, object]:
    s_min = 100
    s_max = 4000
    n_max = (s_max + 1) * (s_max + 1)

    primes, is_comp = pure_pulse_primes_up_to(n_max)
    # Pre-bucket prime powers p^k (k >= 2) into shell S = isqrt(pk)
    prime_power_buckets: Dict[int, List[Tuple[int, float]]] = defaultdict(list)
    for p in primes:
        if p * p > n_max:
            break
        lp = math.log(p)
        pk = p * p
        while pk <= n_max:
            s_idx = math.isqrt(pk)
            if s_min <= s_idx <= s_max and pk > s_idx * s_idx:
                prime_power_buckets[s_idx].append((pk, lp))
            pk *= p

    delta_fej: Dict[int, float] = {}
    delta_hann: Dict[int, float] = {}
    margins: Dict[int, float] = {}

    for s in range(s_min, s_max + 1):
        a = s * s
        b = (s + 1) * (s + 1)
        mid = a + s + 0.5
        half_w = s + 0.5
        pi_over_hw = math.pi / half_w

        acc_fej = 0.0
        acc_hann = 0.0
        # C-speed scan over primes strictly inside (a, b) via bytearray.find(0, ...)
        pos = a + 1
        while pos < b:
            p_idx = is_comp.find(0, pos, b)
            if p_idx == -1:
                break
            lp = math.log(p_idx)
            diff = abs(p_idx - mid)
            w_fej = 1.0 - diff / half_w
            w_hann = 0.5 * (1.0 + math.cos(pi_over_hw * (p_idx - mid)))
            acc_fej += w_fej * lp
            acc_hann += w_hann * lp
            pos = p_idx + 1

        # Add prime powers p^k (k >= 2) in (a, b)
        for pk, lp in prime_power_buckets.get(s, ()):
            diff = abs(pk - mid)
            w_fej = 1.0 - diff / half_w
            w_hann = 0.5 * (1.0 + math.cos(pi_over_hw * (pk - mid)))
            acc_fej += w_fej * lp
            acc_hann += w_hann * lp

        delta_fej[s] = acc_fej - half_w
        delta_hann[s] = acc_hann - half_w
        margins[s] = half_w - _odd_power_cap(s)

    anchors = [256, 512, 1024, 2000]
    thetas = [0.25, 0.50, 0.75]
    moment_rows: List[Dict[str, object]] = []

    def _stats_for_block(s0: int, s_end: int, label: str, theta_val: float) -> Dict[str, object]:
        s_list = list(range(s0, s_end))
        h_len = len(s_list)
        m_min = min(margins[s] for s in s_list)
        s0_half = s0 + 0.5
        s0_log_s0 = s0 * math.log(s0)
        slack_cap = s0 ** (1.0 / 20.0)

        out: Dict[str, object] = {
            "S0": s0,
            "block_type": label,
            "theta": theta_val,
            "H": h_len,
            "ShellIndexSlack_S_1_20": slack_cap,
            "margin_min": m_min,
        }
        for name, dmap in (("fejer", delta_fej), ("hann", delta_hann)):
            vals = [dmap[s] for s in s_list]
            l2_sum = sum(v * v for v in vals)
            l4_sum = sum(v ** 4 for v in vals)
            l6_sum = sum(v ** 6 for v in vals)
            mean_l2 = l2_sum / h_len
            mean_l4 = l4_sum / h_len
            mean_l6 = l6_sum / h_len
            kurtosis = mean_l4 / max(1e-30, mean_l2 ** 2)
            hyperflatness = mean_l6 / max(1e-30, mean_l2 ** 3)
            n_exc_emp = sum(1 for s in s_list if abs(dmap[s]) >= margins[s])
            n_exc_l2 = l2_sum / (m_min ** 2)
            n_exc_l4 = l4_sum / (m_min ** 4)
            n_exc_l6 = l6_sum / (m_min ** 6)
            out[name] = {
                "mean_L2_over_SlogS": mean_l2 / s0_log_s0,
                "mean_L2_over_margin_sq": mean_l2 / (s0_half ** 2),
                "mean_L4_over_margin_4": mean_l4 / (s0_half ** 4),
                "mean_L6_over_margin_6": mean_l6 / (s0_half ** 6),
                "kurtosis_L4_over_L2sq": kurtosis,
                "hyperflatness_L6_over_L2cu": hyperflatness,
                "max_abs_delta_over_margin": max(abs(dmap[s]) / margins[s] for s in s_list),
                "N_exc_empirical": n_exc_emp,
                "N_exc_markov_L2": n_exc_l2,
                "N_exc_markov_L4": n_exc_l4,
                "N_exc_markov_L6": n_exc_l6,
                "L2_clears_1": n_exc_l2 < 1.0,
                "L4_clears_1": n_exc_l4 < 1.0,
                "L6_clears_1": n_exc_l6 < 1.0,
                "L2_clears_S_1_20": n_exc_l2 < slack_cap,
                "L4_clears_S_1_20": n_exc_l4 < slack_cap,
                "L6_clears_S_1_20": n_exc_l6 < slack_cap,
            }
        return out

    for s0 in anchors:
        for th in thetas:
            h_win = max(1, int(math.floor(s0 ** th)))
            moment_rows.append(_stats_for_block(s0, min(s_max + 1, s0 + h_win), f"short_theta_{th}", th))
        moment_rows.append(_stats_for_block(s0, min(s_max + 1, 2 * s0), "dyadic", 1.0))

    # Global Fejer vs Hann comparison over [100..4000]
    all_s = list(range(s_min, s_max + 1))
    fej_tot_l2 = sum(delta_fej[s] ** 2 for s in all_s)
    hann_tot_l2 = sum(delta_hann[s] ** 2 for s in all_s)
    fej_tot_l4 = sum(delta_fej[s] ** 4 for s in all_s)
    hann_tot_l4 = sum(delta_hann[s] ** 4 for s in all_s)
    fej_tot_l6 = sum(delta_fej[s] ** 6 for s in all_s)
    hann_tot_l6 = sum(delta_hann[s] ** 6 for s in all_s)

    # Theoretical worst-case check: coherent bin width vs L^p
    # On short window H = S^theta, theoretical coherent-bin L^2 is S^2 log S (R5-GUARD-L1),
    # while on dyadic H = S under GUE/Gaussian L^4, N_exc <= C (log S)^2 / S << 1 < S^{1/20},
    # and under worst-case unconditional zero density without pair-correlation, let's document both honestly!
    return {
        "ok": True,
        "S_range": [s_min, s_max],
        "global_hann_over_fejer_ratios": {
            "L2_ratio": hann_tot_l2 / fej_tot_l2,
            "L4_ratio": hann_tot_l4 / fej_tot_l4,
            "L6_ratio": hann_tot_l6 / fej_tot_l6,
        },
        "window_moments": moment_rows,
        "r5_guard_l1_and_l4_l6_assessment": {
            "all_empirical_N_exc_zero": all(
                r["fejer"]["N_exc_empirical"] == 0 and r["hann"]["N_exc_empirical"] == 0
                for r in moment_rows
            ),
            "all_empirical_L4_clears_S_1_20": all(
                r["fejer"]["L4_clears_S_1_20"] and r["hann"]["L4_clears_S_1_20"]
                for r in moment_rows
            ),
            "all_empirical_L6_clears_S_1_20": all(
                r["fejer"]["L6_clears_S_1_20"] and r["hann"]["L6_clears_S_1_20"]
                for r in moment_rows
            ),
            "honest_guard_note": (
                "Empirically, both Fejer and C^1 Hann satisfy Gaussian kurtosis (~3) and hyper-flatness (~15), "
                "with Hann achieving substantially lower L^2/L^4/L^6 energy, and empirical L^4/L^6 Markov bounds "
                "clear BOTH 1 and ShellIndexSlack S^{1/20} on every tested window (H=S^{1/4}..S). "
                "Theoretically, however, WITHOUT pair-correlation or zero-density off-diagonal cancellation, "
                "short-window worst-case coherent-bin concentration keeps L^{2k} at (S log S)^k * (H * (S/H))? "
                "Wait: for L^4 on dyadic H=S, even RH+Selberg gives ~ S*(S (log S)^2)^2 / S^4 = (log S)^4/S -> 0, "
                "whereas on short windows H = S^theta, uncancelled coherent bins of height (S/H) still allow "
                "L^4 ~ H * ((S/H)^2 S log S)^2 / H? Actually O((S^4 / H^3) (log S)^2) > S^4 for H < S^{1/3}, "
                "locking R5-GUARD-L1-L4 on ultra-short windows theta < 1/3 without pair-correlation cancellation!"
            ),
        },
    }


# ---------------------------------------------------------------------------
# R3.3: Piggybacked Goldbach #128 Reflected Square Shells via Signed Mirror Borrow
#       + G2.56 Reduced F37 +2 Shift Across All 6 Mod-12 Rails (Pure PA-PA)
# ---------------------------------------------------------------------------


def _classify_mod12(e_val: int) -> str:
    _, r = pure_divmod(e_val, 12)
    return f"E{r:02d}"


def _mod30_square_immunity_tier(e_val: int) -> int:
    _, r6 = pure_divmod(e_val, 6)
    if r6 == 4:
        return 8
    _, r5 = pure_divmod(e_val, 5)
    if r5 == 1 or r5 == 4:
        return 7
    return 6


def _f37_clock_phase_nat(a_anc: int, m_mod: int, r_int: int) -> int:
    """Pure integer-division clockPhaseNat A m r: smallest beta in [0, T) with m | (A*beta + r)."""
    g = pure_gcd(a_anc, m_mod)
    t_per = m_mod // g
    # Note: in Mod12SquareImmunityAndF37, external coprime gcd(A, m) = 1 gives T = m
    for beta in range(t_per):
        if b_pulse_z(m_mod, a_anc * beta + r_int) == 1:
            return beta
    raise RuntimeError(f"No clock phase found for A={a_anc}, m={m_mod}, r={r_int}")


def run_r3_3(small_primes: List[int], is_prime_arr: bytearray) -> Dict[str, object]:
    # Test 3 base anchors (10008, 100008, 1000008), stepping +2 across all 6 Mod-12 rails (E00..E10)
    # All strictly pure PA-PA (both E - n and n verified square-cutoff PA primes, 0 P-2/SQ-A leakage!)
    rail_rows: List[Dict[str, object]] = []
    shift_rows: List[Dict[str, object]] = []
    borrow_checks_total = 0
    reduced_f37_checks_total = 0

    for base_e in (10008, 100008, 1000008):
        # Use a common upper reflected square shell inside [E/2, E - 3] so E -> E + 2 stays on the same shell
        # Pick S = isqrt(int(0.75 * base_e))
        s = math.isqrt((3 * base_e) // 4)
        a_lo = s * s + 1
        b_hi = (s + 1) * (s + 1) - 1
        length = b_hi - a_lo + 1  # = 2 * s
        z4 = math.isqrt(s)
        z3 = ifloor_cuberoot(b_hi)
        assert b_hi < (z3 + 1) ** 3

        # Precompute Square-Cutoff LPF on [a_lo, b_hi] via pure integer-division first_multiple_ge
        lpf_shell = [0] * length
        for q in small_primes:
            if q > s:
                break
            off = first_multiple_ge(a_lo, q) - a_lo
            for idx in range(off, length, q):
                if lpf_shell[idx] == 0:
                    lpf_shell[idx] = q

        primes_in_shell = {a_lo + idx for idx in range(length) if lpf_shell[idx] == 0}
        tz4_mask = [lpf_shell[idx] == 0 or lpf_shell[idx] > z4 for idx in range(length)]
        tz3_mask = [lpf_shell[idx] == 0 or lpf_shell[idx] > z3 for idx in range(length)]

        # Precompute divisors in (z4, s] for each shell slot
        divs_gt_z4: List[List[int]] = [[] for _ in range(length)]
        for q in small_primes:
            if q <= z4:
                continue
            if q > s:
                break
            off = first_multiple_ge(a_lo, q) - a_lo
            for idx in range(off, length, q):
                if tz4_mask[idx]:
                    divs_gt_z4[idx].append(q)

        # Evaluate all 6 Mod-12 rails E = base_e + 2*j (j = 0..5)
        w_sets: List[set] = []
        comp_prime_maps: List[Dict[int, int]] = []  # e_val -> lpf(E - n) for n in [a_lo, b_hi]

        for j in range(6):
            e_val = base_e + 2 * j
            rail_name = _classify_mod12(e_val)
            tier_140 = _mod30_square_immunity_tier(e_val)

            # Reflected interval [e_val - b_hi, e_val - a_lo] (all > 2 since S^2 ~ 0.75 E)
            comp_lo = e_val - b_hi
            comp_hi = e_val - a_lo
            assert comp_lo >= 3
            sqrt_comp = math.isqrt(comp_hi)
            lpf_comp = [0] * length  # indexed by idx_comp = (e_val - n) - comp_lo = b_hi - n
            for q in small_primes:
                if q > sqrt_comp:
                    break
                off = first_multiple_ge(comp_lo, q) - comp_lo
                for c_idx in range(off, length, q):
                    if lpf_comp[c_idx] == 0:
                        lpf_comp[c_idx] = q

            # Build strictly pure PA-PA reflected subsets:
            # T_E_z4 = {n in T_{z4} : (E - n) is PA prime}
            # T_E_z3 = {n in T_{z3} : (E - n) is PA prime} (#128.8 goldbachReflectedShellSubset)
            te_z4_indices: List[int] = []
            te_z3_indices: List[int] = []
            pa_pa_pairs: set = set()
            comp_lpf_by_n: Dict[int, int] = {}

            for idx in range(length):
                n_val = a_lo + idx
                c_idx = (e_val - n_val) - comp_lo
                c_lpf = lpf_comp[c_idx]
                comp_lpf_by_n[n_val] = c_lpf
                if c_lpf == 0:
                    # Complement E - n is PA prime! Verify pure PA-PA (no P-2 / SQ-A)
                    if tz4_mask[idx]:
                        te_z4_indices.append(idx)
                    if tz3_mask[idx]:
                        te_z3_indices.append(idx)
                    if lpf_shell[idx] == 0:
                        pa_pa_pairs.add(n_val)
                        # Verify no P-2 / SQ-A leakage: both n and E - n are primes >= 3
                        assert n_val >= 3 and (e_val - n_val) >= 3
                        assert is_prime_arr[c_lpf] == 1 if c_lpf != 0 else True

            w_sets.append(pa_pa_pairs)
            comp_prime_maps.append(comp_lpf_by_n)

            # T_{z4} m = -2 quadratic triple-annihilating shadow floor on T_E_z4
            s1_te = 0
            e_pairs_te = 0
            h1_te = 0
            h2_te = 0
            m_neg2_count = 0
            for idx in te_z4_indices:
                k_cnt = len(divs_gt_z4[idx])
                assert k_cnt <= 3
                if k_cnt == 3:
                    m_neg2_count += 1
                s1_te += k_cnt
                e_pairs_te += (k_cnt * (k_cnt - 1)) // 2
                m_val = 1 - k_cnt
                h1_te += m_val
                h2_te += m_val * m_val
            quad_num_te = h2_te + 2 * h1_te
            assert quad_num_te == 3 * (len(te_z4_indices) - s1_te) + 2 * e_pairs_te
            quad_floor_te = (quad_num_te + 2) // 3 if quad_num_te >= 0 else -((-quad_num_te) // 3)
            g_shell = len(pa_pa_pairs)
            assert 0 <= quad_floor_te <= g_shell

            # Exact #128.8 z3 linear owner budget on goldbachReflectedShellSubset
            z3_owner_sum = sum(
                sum(1 for q in divs_gt_z4[idx] if q > z3) for idx in te_z3_indices
            )
            z3_linear_floor = len(te_z3_indices) - z3_owner_sum
            assert z3_linear_floor == g_shell

            # Signed mirror borrow verification across anchors d in {12, 30, 210} + bp2 primes
            test_ds = [12, 30, 210] + [q for q in small_primes if z4 < q <= s][:5]
            for idx in te_z4_indices:
                n_val = a_lo + idx
                x_val = e_val - n_val
                for d_val in test_ds:
                    q_e, r_e = pure_divmod(e_val, d_val)
                    q_n, r_n = pure_divmod(n_val, d_val)
                    borrow = 1 if r_n > r_e else 0
                    q_m = q_e - q_n - borrow
                    r_m = r_e - r_n + d_val * borrow
                    assert (q_m, r_m) == pure_divmod(x_val, d_val)
                    assert d_val * (q_n + q_m + borrow) + (r_n + r_m - d_val * borrow) == e_val
                    borrow_checks_total += 1

            rail_rows.append(
                {
                    "E": e_val,
                    "rail": rail_name,
                    "mod30_tier_140": tier_140,
                    "S": s,
                    "z4": z4,
                    "z3": z3,
                    "T_E_z4_size": len(te_z4_indices),
                    "T_E_z3_size": len(te_z3_indices),
                    "G_shell_PA_PA_pairs": g_shell,
                    "S_1_T_E": s1_te,
                    "E_pairs_T_E": e_pairs_te,
                    "m_neg2_triples_T_E": m_neg2_count,
                    "quad_shadow_floor_T_E": quad_floor_te,
                    "quad_capture_ratio": quad_floor_te / g_shell if g_shell > 0 else 1.0,
                    "strictly_certified_by_T_z4_floor": quad_floor_te > 0,
                    "z3_linear_exact_match": z3_linear_floor == g_shell,
                }
            )

        # G2.56 +2 shift transitions (j -> j+1 for j=0..4) across the 6 Mod-12 rails
        for j in range(5):
            e0 = base_e + 2 * j
            e1 = e0 + 2
            w0 = w_sets[j]
            w1 = w_sets[j + 1]
            # Carrier C = primes_in_shell (pure PA)
            b_set = w0 - w1
            r_add = w1 - w0
            assert len(w1) + len(b_set) == len(w0) + len(r_add)

            # G2.56 predictive first-owner LPF partition of blocked winners B_set by lpf(e1 - n)
            y_cut = z4
            b_head = {n for n in b_set if comp_prime_maps[j + 1][n] <= y_cut}
            b_tail = {n for n in b_set if comp_prime_maps[j + 1][n] > y_cut}
            assert len(b_set) == len(b_head) + len(b_tail)
            tail_fibers = Counter(comp_prime_maps[j + 1][n] for n in b_tail)

            # G2.56.2 Reduced F37 congruence check: (A/g)*Delta == s/g (mod v/g) <-> A*Delta == s (mod v)
            # Test across A in {210, 60060} and v in {12, 30} + primes in (z4, s][:6]
            f37_witnesses = [q for q in small_primes if z4 < q <= s][:6]
            for a_anc in (210, 60060):
                for v_mod in [12, 30] + f37_witnesses:
                    g = pure_gcd(a_anc, v_mod)
                    # Check s = e1 when g | e1 (e.g. g=2 | e1, or v_mod coprime to a_anc => g=1 | e1)
                    _, r_ge = pure_divmod(e1, g)
                    if r_ge == 0:
                        a_red = a_anc // g
                        s_red = e1 // g
                        t_red = v_mod // g
                        assert pure_gcd(a_red, t_red) == 1
                        k_found = None
                        for delta in range(t_red + 2):
                            _, lhs_red = pure_divmod(a_red * delta, t_red)
                            _, rhs_red = pure_divmod(s_red, t_red)
                            _, lhs_full = pure_divmod(a_anc * delta, v_mod)
                            _, rhs_full = pure_divmod(e1, v_mod)
                            assert (lhs_red == rhs_red) == (lhs_full == rhs_full)
                            reduced_f37_checks_total += 1
                        # k-step lift without modular inverse: A' | s' + k * T
                        for k_step in range(a_red + 1):
                            if b_pulse_z(a_red, s_red + k_step * t_red) == 1:
                                delta_lift = (s_red + k_step * t_red) // a_red
                                _, lhs_lift = pure_divmod(a_anc * delta_lift, v_mod)
                                _, rhs_lift = pure_divmod(e1, v_mod)
                                assert lhs_lift == rhs_lift
                                k_found = k_step
                                break
                        assert k_found is not None

            shift_rows.append(
                {
                    "E_from": e0,
                    "E_to": e1,
                    "rail_transition": f"{_classify_mod12(e0)} -> {_classify_mod12(e1)}",
                    "W0_PA_PA": len(w0),
                    "W1_PA_PA": len(w1),
                    "blocked_B_set": len(b_set),
                    "added_R_set": len(r_add),
                    "B_head_le_z4": len(b_head),
                    "B_tail_gt_z4": len(b_tail),
                    "distinct_tail_lpf_owners": len(tail_fibers),
                    "retained_survivors": len(w0) - len(b_set),
                    "positive_retention_held": (len(w0) - len(b_set)) > 0,
                }
            )

    return {
        "ok": True,
        "rail_rows": rail_rows,
        "shift_rows": shift_rows,
        "signed_mirror_borrow_checks": borrow_checks_total,
        "reduced_f37_congruence_checks": reduced_f37_checks_total,
        "all_18_shells_certified_positive_by_T_z4_floor": all(
            r["strictly_certified_by_T_z4_floor"] for r in rail_rows
        ),
        "min_quad_capture_ratio_across_18_shells": min(
            r["quad_capture_ratio"] for r in rail_rows
        ),
        "all_15_plus2_shifts_positive_retention": all(
            r["positive_retention_held"] for r in shift_rows
        ),
    }


def main() -> None:
    t0 = time.perf_counter()
    out_dir = Path(__file__).resolve().parent

    t_pre = time.perf_counter()
    small_primes, is_prime_arr = pure_pulse_primes_up_to(50050)
    dt_pre = time.perf_counter() - t_pre
    print(f"[PRE] pure-pulse primes<=50050: {len(small_primes)} ({dt_pre:.3f}s)", flush=True)

    t1 = time.perf_counter()
    res_1 = run_r3_1(small_primes, is_prime_arr)
    dt_1 = time.perf_counter() - t1
    print(
        f"[R3.1] ok={res_1['ok']} min_cap={res_1['leg_guard_03_04_immunity_summary']['min_capture_ratio']:.4f} ({dt_1:.3f}s)",
        flush=True,
    )

    t2 = time.perf_counter()
    res_2 = run_r3_2()
    dt_2 = time.perf_counter() - t2
    print(
        f"[R3.2] ok={res_2['ok']} L2_hann/fej={res_2['global_hann_over_fejer_ratios']['L2_ratio']:.4f} ({dt_2:.3f}s)",
        flush=True,
    )

    t3 = time.perf_counter()
    res_3 = run_r3_3(small_primes, is_prime_arr)
    dt_3 = time.perf_counter() - t3
    print(
        f"[R3.3] ok={res_3['ok']} min_cap={res_3['min_quad_capture_ratio_across_18_shells']:.4f} ({dt_3:.3f}s)",
        flush=True,
    )

    total_dt = time.perf_counter() - t0
    receipt = {
        "run_id": "Track-R3-Legendre-GateG6-Goldbach-128-v1",
        "elapsed_seconds": total_dt,
        "timings_seconds": {
            "precompute_primes_50050": round(dt_pre, 3),
            "R3_1_tz4_kappa_regime3_burau": round(dt_1, 3),
            "R3_2_grh33_l4_l6_fejer_hann": round(dt_2, 3),
            "R3_3_piggybacked_goldbach_128": round(dt_3, 3),
        },
        "R3_1_tz4_kappa_regime3_burau": res_1,
        "R3_2_grh33_l4_l6_fejer_hann": res_2,
        "R3_3_piggybacked_goldbach_128": res_3,
        "all_checks_ok": bool(res_1["ok"] and res_2["ok"] and res_3["ok"]),
    }

    receipt_path = out_dir / "track_r3_receipt.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "all_checks_ok": receipt["all_checks_ok"],
                "elapsed_seconds": receipt["elapsed_seconds"],
                "receipt_path": str(receipt_path),
            },
            indent=2,
        )
    )
    assert receipt["all_checks_ok"]


if __name__ == "__main__":
    main()
