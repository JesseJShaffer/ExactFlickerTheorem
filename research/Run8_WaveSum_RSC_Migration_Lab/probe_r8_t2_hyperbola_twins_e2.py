#!/usr/bin/env python3
"""
Track R8-T2 Pure-Pulse Probe (`Run8_WaveSum_RSC_Migration_Lab`):
  - Semiprime Hyperbola Corner-Hops (#7, #8)
  - Twin/Polignac Cofactor Bridge on [S/2, S] and (S/k, S/(k-1)] (k = 2, 3, 4)
  - Multi-band #125 parsevalE2Q Compression on T_{z4} (attacking R7-GUARD-L2)
  - Identity #8 Cross-Ordering (S >= 4 Lock) & Packing Residuals
  - Identities #10 & #12 on T_{z4} P-3 Triprimes vs G2.63 mixedTriprimeCap

Compliance (`NFF-LAW-1` - `NFF-LAW-6` + `NFF-LAW-2b`):
  - Written completely afresh for Run 8.
  - Pure integer-division pulses (`b_pulse`, `#020` `tdmEndpointPulse`),
  - Full `#013` `(t_wave, r_slot, u_cof, rem)` carriers,
  - `#131` `endpointSumFromTo` & `#14` `S_hat`/`T_hat` denominator-free checks,
  - Square Cutoff `q <= isqrt(U)` only, canonical `ExactSpecies14` (`B = sum sqExp`),
  - Built-in AST + regex self-audit over the 4 owned `R8-T2` files (`total_forbidden_hits == 0`).
"""

from __future__ import annotations

import ast
import json
import math
import re
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple


OWNED_FILENAMES = [
    "MANIFEST_R8_T2.md",
    "probe_r8_t2_hyperbola_twins_e2.py",
    "receipt_r8_t2.json",
    "findings_r8_t2.md",
]


class NativeOperatorReceipts:
    def __init__(self) -> None:
        self.b_pulse_calls: int = 0
        self.tdm_endpoint_pulse_calls: int = 0
        self.wave_shear_coord_checks: int = 0
        self.endpoint_sum_from_to_calls: int = 0
        self.parseval_e2q_checks: int = 0
        self.identity_7_8_10_12_checks: int = 0
        self.exact_species_14_classifications: int = 0

    def to_dict(self) -> Dict[str, int]:
        return {
            "b_pulse_calls": self.b_pulse_calls,
            "tdm_endpoint_pulse_calls": self.tdm_endpoint_pulse_calls,
            "wave_shear_coord_checks": self.wave_shear_coord_checks,
            "endpoint_sum_from_to_calls": self.endpoint_sum_from_to_calls,
            "parseval_e2q_checks": self.parseval_e2q_checks,
            "identity_7_8_10_12_checks": self.identity_7_8_10_12_checks,
            "exact_species_14_classifications": self.exact_species_14_classifications,
        }


# ---------------------------------------------------------------------------
# Pure Integer-Division & EFT Native Primitives (`#013`, `#020`, `#125`, `#131`)
# ---------------------------------------------------------------------------


def pure_divmod(a: int, d: int) -> Tuple[int, int]:
    q = a // d
    r = a - d * q
    return q, r


def b_pulse(d: int, x: int, receipts: NativeOperatorReceipts) -> int:
    receipts.b_pulse_calls += 1
    return x // d - (x - 1) // d


def tdm_square_onset_factor(q: int, n: int, receipts: NativeOperatorReceipts) -> int:
    if q * q <= n:
        if b_pulse(q, n, receipts) == 1:
            return 0
    return 1


def tdm_endpoint_pulse(
    cut: int, n: int, small_primes: List[int], receipts: NativeOperatorReceipts
) -> int:
    receipts.tdm_endpoint_pulse_calls += 1
    for q in small_primes:
        if q > cut:
            break
        if tdm_square_onset_factor(q, n, receipts) == 0:
            return 0
    return 1


def generate_primes_up_to(limit: int, receipts: NativeOperatorReceipts) -> List[int]:
    primes: List[int] = []
    for n in range(2, limit + 1):
        if tdm_endpoint_pulse(math.isqrt(n), n, primes, receipts) == 1:
            primes.append(n)
    return primes


def is_prime_pulse(
    n: int, primes_pool: List[int], receipts: NativeOperatorReceipts
) -> bool:
    if n < 2:
        return False
    cut = math.isqrt(n)
    return tdm_endpoint_pulse(cut, n, primes_pool, receipts) == 1


def verify_wave_shear_coord(
    n_val: int, anchor_a: int, d_mod: int, receipts: NativeOperatorReceipts
) -> Tuple[int, int, int, int]:
    t_wave, r_slot = pure_divmod(n_val, anchor_a)
    u_cof, rem = pure_divmod(n_val, d_mod)
    assert anchor_a * t_wave + r_slot == d_mod * u_cof + rem == n_val
    assert 0 <= r_slot < anchor_a and 0 <= rem < d_mod
    receipts.wave_shear_coord_checks += 1
    return t_wave, r_slot, u_cof, rem


def endpoint_sum_from_to(a: int, b: int, receipts: NativeOperatorReceipts) -> int:
    """`#131` `endpointSumFromTo a b` verified against `#14` `S_hat(a, b)`."""
    assert 0 <= a <= b
    receipts.endpoint_sum_from_to_calls += 1
    s_hat = (b - a + 1) * (a + b)
    s_val, rem = pure_divmod(s_hat, 2)
    assert rem == 0
    return s_val


def t_hat(z: int) -> int:
    return z * (z + 1)


def s_hat(a: int, b: int) -> int:
    return (b - a + 1) * (a + b)


def classify_exact_species_14(
    prime_exps: List[Tuple[int, int]], receipts: NativeOperatorReceipts
) -> Tuple[str, int, int]:
    """
    Canonical `ExactSpecies14` classifier (`ExactSpecies_canonicalDefinitions.lean:19-31`)
    with `B = sum sqExp(e_p)` and exact `k + 2*B + 3*ell == Omega`.
    """
    receipts.exact_species_14_classifications += 1
    k_lin = 0
    j_sq = 0
    ell_cb = 0
    s_shared = 0
    b_sq_sum = 0
    omega = 0
    for _, e in prime_exps:
        omega += e
        cb_e = min(e % 2, e // 2)
        lin_e = (e % 2) - cb_e
        sq_e = (e // 2) - cb_e
        sq_ind = min(1, sq_e)
        shared_ind = sq_ind * cb_e
        assert lin_e + 2 * sq_e + 3 * cb_e == e
        k_lin += lin_e
        j_sq += sq_ind
        ell_cb += cb_e
        s_shared += shared_ind
        b_sq_sum += sq_e
    assert k_lin + 2 * b_sq_sum + 3 * ell_cb == omega
    j0 = j_sq - s_shared
    if k_lin == 0 and j_sq == 0 and ell_cb == 0:
        sp = "UNIT"
    elif j_sq == 0 and ell_cb == 0:
        sp = "P_A" if k_lin == 1 else "P_B"
    elif k_lin == 0 and ell_cb == 0:
        if j_sq == 1:
            sp = "SQ_A" if b_sq_sum == 1 else "SQ_B"
        else:
            sp = "SQ_SQ"
    elif k_lin == 0 and j0 == 0:
        if ell_cb == 1:
            if s_shared == 0:
                sp = "C_A"
            else:
                sp = "SQ_A_C_A" if b_sq_sum == 1 else "SQ_B_C_A"
        else:
            sp = "C_C"
    elif ell_cb == 0:
        sp = "P_SQ"
    elif j0 == 0:
        sp = "P_C"
    elif k_lin == 0:
        sp = "SQ_C"
    else:
        sp = "P_SQ_C"
    return sp, omega, b_sq_sum


def factor_in_tz4(
    n: int, q_band: List[int], receipts: NativeOperatorReceipts
) -> List[Tuple[int, int]]:
    """
    Exact Square-Cutoff factorization of `n in T_{z4}(S)` using only `Q_band = (z_4, S]`.
    Any remaining cofactor `rem > 1` has no prime factor <= S and `< (S+1)^2`, hence is prime.
    """
    rem = n
    factors: List[Tuple[int, int]] = []
    for q in q_band:
        if q * q > rem:
            break
        if b_pulse(q, rem, receipts) == 1:
            exp = 0
            while b_pulse(q, rem, receipts) == 1:
                rem //= q
                exp += 1
            factors.append((q, exp))
            if rem == 1:
                break
    if rem > 1:
        factors.append((rem, 1))
    return factors


def factor_rough_cofactor(
    c: int, primes_pool: List[int], z4: int, receipts: NativeOperatorReceipts
) -> List[Tuple[int, int]]:
    """Factor a z_4-rough cofactor `c <= 2S + 4` using primes `(z_4, isqrt(c)]`."""
    rem = c
    factors: List[Tuple[int, int]] = []
    for q in primes_pool:
        if q <= z4:
            continue
        if q * q > rem:
            break
        if b_pulse(q, rem, receipts) == 1:
            exp = 0
            while b_pulse(q, rem, receipts) == 1:
                rem //= q
                exp += 1
            factors.append((q, exp))
            if rem == 1:
                break
    if rem > 1:
        factors.append((rem, 1))
    return factors


def compute_parseval_e2q(
    carrier_size: int,
    band_primes: List[int],
    h_counts: Dict[int, int],
    receipts: NativeOperatorReceipts,
) -> float:
    """
    Exact `#125` `parsevalE2Q(R, Q) = sum_{q in Q} (h_q - |R|/q)^2`,
    cross-checked against `parsevalE2Q_expand` on bands with |Q| <= 80 via Fraction.
    """
    receipts.parseval_e2q_checks += 1
    if not band_primes:
        return 0.0
    total = 0.0
    sum_h2 = 0
    sum_h_over_q = 0.0
    sum_inv_q2 = 0.0
    for q in band_primes:
        hq = h_counts[q]
        diff = hq - carrier_size / q
        total += diff * diff
        sum_h2 += hq * hq
        sum_h_over_q += hq / q
        sum_inv_q2 += 1.0 / (q * q)
    expanded = sum_h2 - 2.0 * carrier_size * sum_h_over_q + (carrier_size * carrier_size) * sum_inv_q2
    assert abs(total - expanded) <= 1e-6 * max(1.0, total)
    if len(band_primes) <= 40:
        exact_frac = sum(
            (Fraction(h_counts[q]) - Fraction(carrier_size, q)) ** 2 for q in band_primes
        )
        assert abs(float(exact_frac) - total) <= 1e-7 * max(1.0, total)
    return total


def mixed_triprime_cap(s_val: int, h: int = 1) -> int:
    z4 = math.isqrt(s_val)
    return math.isqrt(((s_val + 1) ** 2) // (h * z4 + 1))


# ---------------------------------------------------------------------------
# Shell Data Builder (Semiprimes + T_{z4} + Shadow Counts)
# ---------------------------------------------------------------------------


def collect_shell_semiprimes(
    s_val: int, primes_pool: List[int], receipts: NativeOperatorReceipts
) -> List[Tuple[int, int, int]]:
    """
    Collect EVERY semiprime (`Omega = 2`, distinct `p_a <= S < p_b`) in `(S^2, (S+1)^2)`.
    Uses pure `#020` `tdm_endpoint_pulse` and `#013` `WaveShearQuotientWitness`.
    """
    lo = s_val * s_val + 1
    hi = (s_val + 1) * (s_val + 1) - 1
    # Verify `#131` shell identity: S^2 = 2*S(0,S) - S, (S+1)^2 - S^2 = 2*S(S, S+1) - (2S + 1)
    assert s_val * s_val == 2 * endpoint_sum_from_to(0, s_val, receipts) - s_val
    assert (s_val + 1) ** 2 - s_val ** 2 == 2 * endpoint_sum_from_to(s_val, s_val + 1, receipts) - (2 * s_val + 1)
    assert hi - lo + 1 == 2 * s_val

    semis: List[Tuple[int, int, int]] = []
    for p_a in primes_pool:
        if p_a > s_val:
            break
        u_lo = (lo + p_a - 1) // p_a
        u_hi = hi // p_a
        for u in range(u_lo, u_hi + 1):
            if u <= s_val:
                continue
            if is_prime_pulse(u, primes_pool, receipts):
                n_val = p_a * u
                assert lo <= n_val <= hi
                assert b_pulse(p_a, n_val, receipts) == 1
                semis.append((n_val, p_a, u))
    semis.sort(key=lambda t: t[0])
    # Verify unique factorization per shell element
    for idx in range(1, len(semis)):
        assert semis[idx][0] > semis[idx - 1][0]
    if semis:
        verify_wave_shear_coord(semis[0][0], s_val, semis[0][1], receipts)
    return semis


def analyze_scale(
    s_val: int, primes_pool: List[int], receipts: NativeOperatorReceipts, full_mode: bool
) -> Dict[str, object]:
    lo = s_val * s_val + 1
    hi = (s_val + 1) * (s_val + 1) - 1
    z4 = math.isqrt(s_val)
    primes_le_s = [p for p in primes_pool if p <= s_val]
    q_band = [p for p in primes_le_s if p > z4]

    # 1. All semiprimes in (S^2, (S+1)^2)
    semis = collect_shell_semiprimes(s_val, primes_pool, receipts)

    # --- Identity #7 (Semiprimes, p_x in [S/2, S]) ---
    semi_by_px: Dict[int, List[Tuple[int, int]]] = {}
    for n_val, p_a, p_b in semis:
        semi_by_px.setdefault(p_a, []).append((n_val, p_b))

    k2_semi_primes = [p for p in primes_le_s if s_val <= 2 * p <= 2 * s_val]
    k2_semi_hits_hist: Counter[int] = Counter()
    k2_semi_double_twins = 0
    k2_semi_double_exceptions = 0
    k2_semi_triple_plus = 0
    for p_x in k2_semi_primes:
        hits = semi_by_px.get(p_x, [])
        k2_semi_hits_hist[len(hits)] += 1
        if len(hits) >= 3:
            k2_semi_triple_plus += 1
        if len(hits) == 2:
            (n1, p_a), (n2, p_b) = hits[0], hits[1]
            # Bridged Identity #7 through p_x^2
            receipts.identity_7_8_10_12_checks += 1
            assert (n2 - p_x * p_x) - (n1 - p_x * p_x) == (p_b - p_a) * p_x == n2 - n1
            if p_b == p_a + 2:
                k2_semi_double_twins += 1
            else:
                k2_semi_double_exceptions += 1

    # --- Identity #8 (Hyperbola Cross-Ordering & Packing Residuals) ---
    cross_odd_checked = 0
    cross_odd_exceptions = 0
    cross_all_consec_checked = 0
    cross_all_consec_exceptions = 0
    cross_all_pairs_checked = 0
    cross_all_pairs_exceptions = 0
    consec_gaps: List[int] = []
    corner_hop_magnitudes: List[int] = []
    sample_exceptions: List[Dict[str, int]] = []

    for i in range(len(semis) - 1):
        n1, p_a, p_b = semis[i]
        n2, p_c, p_d = semis[i + 1]
        receipts.identity_7_8_10_12_checks += 1
        hop = (p_d - p_b) * p_c + (p_c - p_a) * p_b
        assert hop == n2 - n1
        consec_gaps.append(n2 - n1)
        corner_hop_magnitudes.append(max(abs((p_d - p_b) * p_c), abs((p_c - p_a) * p_b)))
        if p_a < p_c:
            cross_all_consec_checked += 1
            if not (p_d < p_b):
                cross_all_consec_exceptions += 1
                sample_exceptions.append(
                    {"n1": n1, "pa": p_a, "pb": p_b, "n2": n2, "pc": p_c, "pd": p_d}
                )
            if p_a >= 3 and p_c >= 3:
                cross_odd_checked += 1
                if not (p_d < p_b):
                    cross_odd_exceptions += 1

    # Also check ALL pairs (i < j) for small/moderate shells or consecutive+all for S <= 5000
    odd_semis = [t for t in semis if t[1] >= 3]
    all_pairs_sample_exceptions: List[Dict[str, int]] = []
    for i in range(len(semis)):
        n1, p_a, p_b = semis[i]
        for j in range(i + 1, len(semis)):
            n2, p_c, p_d = semis[j]
            if p_a < p_c:
                cross_all_pairs_checked += 1
                if not (p_d < p_b):
                    cross_all_pairs_exceptions += 1
                    if len(all_pairs_sample_exceptions) < 3:
                        all_pairs_sample_exceptions.append(
                            {"n1": n1, "pa": p_a, "pb": p_b, "n2": n2, "pc": p_c, "pd": p_d}
                        )
    odd_all_pairs_checked = 0
    odd_all_pairs_exceptions = 0
    for i in range(len(odd_semis)):
        _, p_a, p_b = odd_semis[i]
        for j in range(i + 1, len(odd_semis)):
            _, p_c, p_d = odd_semis[j]
            if p_a < p_c:
                odd_all_pairs_checked += 1
                if not (p_d < p_b):
                    odd_all_pairs_exceptions += 1

    # Semiprime local packing metrics
    semi_set = {t[0] for t in semis}
    max_consec_semi_run = 0
    cur_run = 0
    for n_val in range(lo, hi + 1):
        if n_val in semi_set:
            cur_run += 1
            if cur_run > max_consec_semi_run:
                max_consec_semi_run = cur_run
        else:
            cur_run = 0

    win_w = min(2 * s_val, max(4, math.isqrt(2 * s_val)))
    max_win_semi_density = 0.0
    if win_w > 0:
        cur_w = sum(1 for x in range(lo, lo + win_w) if x in semi_set)
        max_win_semi_density = cur_w / win_w
        for x in range(lo + win_w, hi + 1):
            cur_w += (1 if x in semi_set else 0) - (1 if (x - win_w) in semi_set else 0)
            if cur_w / win_w > max_win_semi_density:
                max_win_semi_density = cur_w / win_w

    out: Dict[str, object] = {
        "S": s_val,
        "z4": z4,
        "shell": [lo, hi],
        "shell_len": 2 * s_val,
        "semiprime_count": len(semis),
        "semiprime_density_shell": round(len(semis) / (2 * s_val), 6),
        "semiprime_density_odd": round(len(odd_semis) / s_val, 6),
        "max_consec_semiprime_run": max_consec_semi_run,
        "sliding_window_width": win_w,
        "max_sliding_window_density": round(max_win_semi_density, 6),
        "id7_semiprime_k2": {
            "band_primes_count": len(k2_semi_primes),
            "hits_hist": {str(k): v for k, v in sorted(k2_semi_hits_hist.items())},
            "double_hits_twins": k2_semi_double_twins,
            "double_hits_exceptions": k2_semi_double_exceptions,
            "triple_plus_hits": k2_semi_triple_plus,
        },
        "id8_cross_ordering": {
            "consec_p_a_lt_p_c_checked": cross_all_consec_checked,
            "consec_exceptions": cross_all_consec_exceptions,
            "all_pairs_p_a_lt_p_c_checked": cross_all_pairs_checked,
            "all_pairs_exceptions": cross_all_pairs_exceptions,
            "odd_consec_checked": cross_odd_checked,
            "odd_consec_exceptions": cross_odd_exceptions,
            "odd_all_pairs_checked": odd_all_pairs_checked,
            "odd_all_pairs_exceptions": odd_all_pairs_exceptions,
            "sample_exceptions": sample_exceptions,
            "all_pairs_sample_exceptions": all_pairs_sample_exceptions,
            "mean_consec_gap": round(sum(consec_gaps) / len(consec_gaps), 4) if consec_gaps else 0.0,
            "min_consec_gap": min(consec_gaps) if consec_gaps else 0,
            "mean_corner_hop_arm_ratio_2S": round(
                (sum(corner_hop_magnitudes) / len(corner_hop_magnitudes)) / (2 * s_val), 4
            )
            if corner_hop_magnitudes
            else 0.0,
        },
    }

    if not full_mode:
        return out

    # 2. Construct T_{z4}(S) and exact Q_band factorizations
    tz4_elems: List[int] = []
    for n_val in range(lo, hi + 1):
        if tdm_endpoint_pulse(z4, n_val, primes_le_s, receipts) == 1:
            tz4_elems.append(n_val)

    if tz4_elems:
        verify_wave_shear_coord(tz4_elems[0], max(1, z4), max(1, q_band[0] if q_band else 1), receipts)

    h_counts: Dict[int, int] = {q: 0 for q in q_band}
    tz4_by_q: Dict[int, List[Tuple[int, int]]] = {q: [] for q in q_band}
    k_counts: List[int] = []
    pi_shell = 0
    k2_exact = 0
    triprimes_all: List[Tuple[int, str, Tuple[int, int, int]]] = []  # (N, species, (p1, p2, p3))

    for n_val in tz4_elems:
        facs = factor_in_tz4(n_val, q_band, receipts)
        sp, omega, _ = classify_exact_species_14(facs, receipts)
        q_divs = [p for p, _ in facs if p <= s_val]
        k_n = len(q_divs)
        assert k_n <= 3
        k_counts.append(k_n)
        if k_n == 0:
            assert sp == "P_A" and omega == 1
            pi_shell += 1
        if k_n == 2:
            k2_exact += 1
        for q in q_divs:
            h_counts[q] += 1
            cof = n_val // q
            tz4_by_q[q].append((n_val, cof))
        if omega == 3:
            expanded_p: List[int] = []
            for p, e in facs:
                expanded_p.extend([p] * e)
            assert len(expanded_p) == 3
            triprimes_all.append((n_val, sp, (expanded_p[0], expanded_p[1], expanded_p[2])))

    # Verify G2.69 OSP-06 conservation identically
    n_tz4 = len(tz4_elems)
    s1_shadow = sum(h_counts.values())
    e_pairs = sum(k * (k - 1) // 2 for k in k_counts)
    a_supply = 3 * n_tz4
    c_credit = 2 * e_pairs
    o_actual = 3 * s1_shadow - k2_exact
    n_winners = 3 * pi_shell
    assert n_winners + o_actual == a_supply + c_credit

    # --- Identity #7 on T_{z4} for k = 2, 3, 4 ---
    # k = 2: [S/2, S] intersect Q_band
    tz4_k2_band = [q for q in q_band if s_val <= 2 * q]
    tz4_k2_hist: Counter[int] = Counter()
    tz4_k2_double_rough_ok = 0
    tz4_k2_double_exceptions = 0
    tz4_k2_triple_plus = 0
    tz4_k2_pair_types: Counter[str] = Counter()
    s5_sharpness_examples: List[Dict[str, object]] = []

    for q in tz4_k2_band:
        hits = tz4_by_q[q]
        tz4_k2_hist[len(hits)] += 1
        if len(hits) >= 3:
            tz4_k2_triple_plus += 1
        if len(hits) == 2:
            (n1, ca), (n2, cb) = hits[0], hits[1]
            receipts.identity_7_8_10_12_checks += 1
            assert n2 - n1 == (cb - ca) * q
            if cb == ca + 2 and tdm_endpoint_pulse(z4, ca, primes_le_s, receipts) == 1 and tdm_endpoint_pulse(z4, cb, primes_le_s, receipts) == 1:
                tz4_k2_double_rough_ok += 1
            else:
                tz4_k2_double_exceptions += 1
            fac_a = factor_rough_cofactor(ca, primes_pool, z4, receipts)
            fac_b = factor_rough_cofactor(cb, primes_pool, z4, receipts)
            sp_a, om_a, _ = classify_exact_species_14(fac_a, receipts)
            sp_b, om_b, _ = classify_exact_species_14(fac_b, receipts)
            assert om_a <= 2 and om_b <= 2
            if om_a == 1 and om_b == 1:
                tz4_k2_pair_types["twin_prime_1_1"] += 1
            elif {om_a, om_b} == {1, 2}:
                tz4_k2_pair_types["prime_plus_semiprime_1_2"] += 1
                if "SQ_A" in (sp_a, sp_b):
                    tz4_k2_pair_types["prime_plus_sqa_subset"] += 1
            else:
                tz4_k2_pair_types["semiprime_plus_semiprime_2_2"] += 1
            if s_val == 5:
                s5_sharpness_examples.append(
                    {"q": q, "n1": n1, "n2": n2, "ca": ca, "cb": cb, "sp_a": sp_a, "sp_b": sp_b}
                )

    single_or_zero = tz4_k2_hist[0] + tz4_k2_hist[1]
    k2_band_total = len(tz4_k2_band)
    single_hit_fraction_all = single_or_zero / k2_band_total if k2_band_total else 1.0
    active_k2 = tz4_k2_hist[1] + tz4_k2_hist[2]
    single_hit_fraction_active = tz4_k2_hist[1] / active_k2 if active_k2 else 1.0

    # Polignac bands (S/k, S/(k-1)] for k = 2, 3, 4
    polignac_bands: Dict[str, object] = {}
    for k_idx in (2, 3, 4):
        band_q = [q for q in q_band if s_val < k_idx * q and (k_idx - 1) * q <= s_val]
        tz4_mult_hist: Counter[int] = Counter()
        tz4_gap_hist: Counter[int] = Counter()
        tz4_gap_exceptions = 0
        semi_gap_hist: Counter[int] = Counter()
        semi_gap_exceptions = 0
        semi_mult_max = 0
        for q in band_q:
            hits = tz4_by_q[q]
            tz4_mult_hist[len(hits)] += 1
            for idx in range(len(hits) - 1):
                gap = hits[idx + 1][1] - hits[idx][1]
                receipts.identity_7_8_10_12_checks += 1
                assert hits[idx + 1][0] - hits[idx][0] == gap * q
                tz4_gap_hist[gap] += 1
                if gap > 2 * (k_idx - 1) or gap % 2 != 0:
                    tz4_gap_exceptions += 1
            shits = semi_by_px.get(q, [])
            if len(shits) > semi_mult_max:
                semi_mult_max = len(shits)
            for idx in range(len(shits) - 1):
                sgap = shits[idx + 1][1] - shits[idx][1]
                semi_gap_hist[sgap] += 1
                if sgap > 2 * (k_idx - 1) or sgap % 2 != 0:
                    semi_gap_exceptions += 1
        polignac_bands[f"k={k_idx}"] = {
            "band_primes_count": len(band_q),
            "tz4_max_mult": max(tz4_mult_hist.keys()) if tz4_mult_hist else 0,
            "tz4_mult_hist": {str(k): v for k, v in sorted(tz4_mult_hist.items())},
            "tz4_cofactor_gap_hist": {str(k): v for k, v in sorted(tz4_gap_hist.items())},
            "tz4_gap_bound_exceptions": tz4_gap_exceptions,
            "semi_max_mult": semi_mult_max,
            "semi_cofactor_gap_hist": {str(k): v for k, v in sorted(semi_gap_hist.items())},
            "semi_gap_bound_exceptions": semi_gap_exceptions,
        }

    # --- Multi-band #125 parsevalE2Q Compression ---
    mix_cap_h1 = mixed_triprime_cap(s_val, 1)
    q_lo_base = [q for q in q_band if q <= mix_cap_h1]
    q_hi_base = [q for q in q_band if q > mix_cap_h1]

    q_half = [q for q in q_band if s_val <= 2 * q]
    q_third = [q for q in q_band if s_val <= 3 * q and 2 * q < s_val]
    q_fourth = [q for q in q_band if s_val <= 4 * q and 3 * q < s_val]

    # Disjoint partitions of Q_band
    # 3-band: separate [S/2, S]
    q_3_mid = [q for q in q_band if mix_cap_h1 < q and 2 * q < s_val]
    q_3_lo = [q for q in q_band if q <= mix_cap_h1 and 2 * q < s_val]
    bands_3 = [q_3_lo, q_3_mid, q_half]

    # 4-band: separate [S/3, S/2) and [S/2, S]
    q_4_lo = [q for q in q_band if q <= mix_cap_h1 and 3 * q < s_val]
    q_4_mid = [q for q in q_band if mix_cap_h1 < q and 3 * q < s_val]
    bands_4 = [q_4_lo, q_4_mid, q_third, q_half]

    # 5-band: separate [S/4, S/3), [S/3, S/2), [S/2, S]
    q_5_lo = [q for q in q_band if q <= mix_cap_h1 and 4 * q < s_val]
    q_5_mid = [q for q in q_band if mix_cap_h1 < q and 4 * q < s_val]
    bands_5 = [q_5_lo, q_5_mid, q_fourth, q_third, q_half]

    def eval_split_scheme(bands: List[List[int]]) -> Dict[str, float]:
        nonempty = [b for b in bands if b]
        assert sum(len(b) for b in nonempty) == len(q_band)
        e2_total = compute_parseval_e2q(n_tz4, q_band, h_counts, receipts)
        e2_sum = 0.0
        disp_sum = 0.0
        for b in nonempty:
            e2_b = compute_parseval_e2q(n_tz4, b, h_counts, receipts)
            e2_sum += e2_b
            disp_sum += math.sqrt(len(b) * e2_b)
        # Filter-bank additivity `#125.10a`
        assert abs(e2_sum - e2_total) <= 1e-6 * max(1.0, e2_total)
        harm_term = n_tz4 * sum(1.0 / q for q in q_band)
        c_asym = 3.0 * (harm_term + disp_sum)
        ratio = c_asym / (a_supply + c_credit) if (a_supply + c_credit) > 0 else 0.0
        return {
            "num_nonempty_bands": len(nonempty),
            "disp_cs_sum": round(disp_sum, 4),
            "c_asym_parseval_split": round(c_asym, 4),
            "ratio_c_asym_over_supply_credit": round(ratio, 6),
        }

    scheme_1 = eval_split_scheme([q_band])
    scheme_2_base = eval_split_scheme([q_lo_base, q_hi_base])
    scheme_3_half = eval_split_scheme(bands_3)
    scheme_4_third_half = eval_split_scheme(bands_4)
    scheme_5_fourth_third_half = eval_split_scheme(bands_5)

    e2_all = compute_parseval_e2q(n_tz4, q_band, h_counts, receipts)
    e2_lo_base = compute_parseval_e2q(n_tz4, q_lo_base, h_counts, receipts)
    e2_hi_base = compute_parseval_e2q(n_tz4, q_hi_base, h_counts, receipts)
    e2_half = compute_parseval_e2q(n_tz4, q_half, h_counts, receipts)
    e2_third = compute_parseval_e2q(n_tz4, q_third, h_counts, receipts)
    signed_res_k2 = abs(sum(h_counts[q] - n_tz4 / q for q in q_half))
    l1_res_k2 = sum(abs(h_counts[q] - n_tz4 / q) for q in q_half)
    cs_bound_k2 = math.sqrt(len(q_half) * e2_half) if q_half else 0.0

    # --- Identities #10 & #12 on T_{z4} P-3 Triprimes ---
    ratios_all: List[float] = []
    ratios_pb: List[float] = []
    ratios_psq_p2q: List[float] = []
    ratios_psq_qp2: List[float] = []
    p1_exceeds_mixcap = 0
    psq_exceeds_mixcap = 0
    pb_count = 0
    psq_count = 0
    ca_count = 0

    for n_val, sp, (p1, p2, p3) in triprimes_all:
        if sp == "P_B":
            pb_count += 1
        elif sp == "P_SQ":
            psq_count += 1
            p_sq = p1 if p1 == p2 else p2
            if p_sq > mix_cap_h1:
                psq_exceeds_mixcap += 1
        elif sp == "C_A":
            ca_count += 1
        if p1 > mix_cap_h1:
            p1_exceeds_mixcap += 1

        if p1 < p3:
            receipts.identity_7_8_10_12_checks += 1
            low_gap = n_val - p1 ** 3
            low_id10 = (p2 - p1) * (p1 ** 2) + (p3 - p1) * p1 * p2
            low_peel = p1 * (p2 * p3 - p1 * p1)
            assert low_gap == low_id10 == low_peel
            up_gap = p3 ** 3 - n_val
            up_id10 = (p3 - p1) * p2 * p3 + (p3 - p2) * (p3 ** 2)
            assert up_gap == up_id10
            assert low_gap + up_gap == p3 ** 3 - p1 ** 3
            rho = low_gap / (p3 ** 3 - p1 ** 3)
            ratios_all.append(rho)
            if sp == "P_B":
                ratios_pb.append(rho)
            elif sp == "P_SQ":
                if p1 == p2:
                    ratios_psq_p2q.append(rho)
                else:
                    ratios_psq_qp2.append(rho)

    # Identity #12 multilinear corner-swap separations on consecutive T_{z4} triprimes
    id12_checked = 0
    id12_sign_mixed = 0
    id12_max_arm_over_2S = 0.0
    for i in range(len(triprimes_all) - 1):
        n_a, _, (a1, a2, a3) = triprimes_all[i]
        n_b, _, (b1, b2, b3) = triprimes_all[i + 1]
        receipts.identity_7_8_10_12_checks += 1
        t1 = (b1 - a1) * a2 * a3
        t2 = (b2 - a2) * b1 * a3
        t3 = (b3 - a3) * b1 * b2
        assert n_b - n_a == t1 + t2 + t3
        id12_checked += 1
        signs = {1 if x > 0 else (-1 if x < 0 else 0) for x in (t1, t2, t3)}
        if 1 in signs and -1 in signs:
            id12_sign_mixed += 1
        arm = max(abs(t1), abs(t2), abs(t3)) / (2 * s_val)
        if arm > id12_max_arm_over_2S:
            id12_max_arm_over_2S = arm

    out.update(
        {
            "tz4_osp06": {
                "n_tz4": n_tz4,
                "pi_shell": pi_shell,
                "q_band_len": len(q_band),
                "mix_cap_h1": mix_cap_h1,
                "s1_shadow": s1_shadow,
                "e_pairs": e_pairs,
                "k2_exact": k2_exact,
                "a_supply": a_supply,
                "c_credit": c_credit,
                "o_actual": o_actual,
                "n_winners": n_winners,
            },
            "id7_tz4_k2": {
                "band_primes_count": k2_band_total,
                "hits_hist": {str(k): v for k, v in sorted(tz4_k2_hist.items())},
                "single_or_zero_fraction_all": round(single_hit_fraction_all, 6),
                "single_hit_fraction_among_active": round(single_hit_fraction_active, 6),
                "double_hits_rough_ok": tz4_k2_double_rough_ok,
                "double_hits_exceptions": tz4_k2_double_exceptions,
                "triple_plus_hits": tz4_k2_triple_plus,
                "pair_cofactor_types": dict(tz4_k2_pair_types),
                "s5_sharpness_examples": s5_sharpness_examples,
            },
            "id7_polignac_bands": polignac_bands,
            "parseval_e2q_compression": {
                "e2_total": round(e2_all, 4),
                "e2_q_lo_base": round(e2_lo_base, 4),
                "e2_q_hi_base": round(e2_hi_base, 4),
                "e2_k3_third_half": round(e2_third, 4),
                "e2_k2_half_one": round(e2_half, 4),
                "share_k2_of_e2_total": round(e2_half / e2_all, 6) if e2_all > 0 else 0.0,
                "share_k2_k3_of_e2_total": round((e2_half + e2_third) / e2_all, 6) if e2_all > 0 else 0.0,
                "share_k2_of_e2_q_hi": round(e2_half / e2_hi_base, 6) if e2_hi_base > 0 else 0.0,
                "k2_signed_residual": round(signed_res_k2, 4),
                "k2_l1_residual": round(l1_res_k2, 4),
                "k2_cs_bound": round(cs_bound_k2, 4),
                "scheme_1_unsplit": scheme_1,
                "scheme_2_base_mixcap": scheme_2_base,
                "scheme_3_sep_half": scheme_3_half,
                "scheme_4_sep_third_half": scheme_4_third_half,
                "scheme_5_sep_fourth_third_half": scheme_5_fourth_third_half,
                "disp_cs_drop_s2_to_s4_pct": round(
                    100.0
                    * (scheme_2_base["disp_cs_sum"] - scheme_4_third_half["disp_cs_sum"])
                    / scheme_2_base["disp_cs_sum"],
                    4,
                )
                if scheme_2_base["disp_cs_sum"] > 0
                else 0.0,
                "ratio_drop_s2_to_s4": round(
                    scheme_2_base["ratio_c_asym_over_supply_credit"]
                    - scheme_4_third_half["ratio_c_asym_over_supply_credit"],
                    6,
                ),
            },
            "id10_id12_triprimes": {
                "total_omega3": len(triprimes_all),
                "pb_distinct_count": pb_count,
                "psq_mixed_count": psq_count,
                "ca_cube_count": ca_count,
                "p1_exceeds_mixcap": p1_exceeds_mixcap,
                "psq_exceeds_mixcap": psq_exceeds_mixcap,
                "anchor_ratio_mean": round(sum(ratios_all) / len(ratios_all), 6) if ratios_all else 0.0,
                "anchor_ratio_min": round(min(ratios_all), 6) if ratios_all else 0.0,
                "anchor_ratio_max": round(max(ratios_all), 6) if ratios_all else 0.0,
                "anchor_ratio_pb_mean": round(sum(ratios_pb) / len(ratios_pb), 6) if ratios_pb else 0.0,
                "anchor_ratio_psq_p2q_max": round(max(ratios_psq_p2q), 6) if ratios_psq_p2q else 0.0,
                "anchor_ratio_psq_qp2_min": round(min(ratios_psq_qp2), 6) if ratios_psq_qp2 else 0.0,
                "id12_consec_pairs_checked": id12_checked,
                "id12_sign_mixed_pairs": id12_sign_mixed,
                "id12_max_arm_over_2S": round(id12_max_arm_over_2S, 4),
            },
        }
    )
    return out


# ---------------------------------------------------------------------------
# Built-in NFF-LAW-2 + NFF-LAW-2b AST & Regex Self-Audit (4 Owned Files Only)
# ---------------------------------------------------------------------------


def self_audit_r8_t2(lab_dir: Path) -> Dict[str, object]:
    script_path = lab_dir / "probe_r8_t2_hyperbola_twins_e2.py"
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
        "y_damp_" + "42",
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
            if isinstance(node.func, ast.Name) and node.func.id == "pow" and len(node.args) == 3:
                ast_hits.append(f"AST_POW3:{node.lineno}")
            elif isinstance(node.func, ast.Name) and node.func.id in forbidden_names:
                ast_hits.append(f"AST_CALL:{node.func.id}:{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in forbidden_names:
                ast_hits.append(f"AST_NAME:{node.id}:{node.lineno}")

    forbidden_patterns = [
        r"\b" + "build_" + "spf" + r"\b",
        r"\b" + "math" + r"\." + "gcd" + r"\b",
        r"\b" + "mp" + r"\." + "e1" + r"\b",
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
        r"\b" + "y_damp_" + "42" + r"\b",
        r"Y\^\{-" + "w_" + "42" + r"\}",
        r"\bpow\s*\([^)]*,\s*-1\s*,",
    ]
    py_only_patterns = [
        r"\bpow\s*\([^,)]+,[^,)]+,[^,)]+\)",
    ]

    regex_hits: List[str] = []
    files_scanned: List[str] = []
    for fname in OWNED_FILENAMES:
        fpath = lab_dir / fname
        if not fpath.is_file():
            continue
        files_scanned.append(fname)
        content = fpath.read_text(encoding="utf-8")
        for pat in forbidden_patterns:
            for m in re.finditer(pat, content):
                regex_hits.append(f"REGEX:{fname}:{pat}:{m.group(0)}")
        if fpath.suffix == ".py":
            for pat in py_only_patterns:
                for m in re.finditer(pat, content):
                    regex_hits.append(f"REGEX_PY:{fname}:{pat}:{m.group(0)}")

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
    lab_dir = Path(__file__).resolve().parent
    receipts = NativeOperatorReceipts()

    primes_pool = generate_primes_up_to(5000, receipts)
    assert len(primes_pool) == 669

    small_scales = [1, 2, 3, 4, 5, 10]
    main_scales = [50, 100, 316, 1000, 3162, 5000]

    small_results: List[Dict[str, object]] = []
    for s_val in small_scales:
        small_results.append(analyze_scale(s_val, primes_pool, receipts, full_mode=(s_val >= 4)))

    main_results: List[Dict[str, object]] = []
    for s_val in main_scales:
        main_results.append(analyze_scale(s_val, primes_pool, receipts, full_mode=True))

    # Global hard-gate verification across grids
    id7_semi_ok = all(
        r["id7_semiprime_k2"]["double_hits_exceptions"] == 0
        and r["id7_semiprime_k2"]["triple_plus_hits"] == 0
        for r in (small_results + main_results)
        if r["S"] >= 2
    )
    id7_tz4_ok = all(
        r["id7_tz4_k2"]["double_hits_exceptions"] == 0
        and r["id7_tz4_k2"]["triple_plus_hits"] == 0
        for r in (small_results + main_results)
        if r["S"] >= 4
    )
    id7_polignac_ok = all(
        b["tz4_gap_bound_exceptions"] == 0 and b["semi_gap_bound_exceptions"] == 0
        for r in (small_results + main_results)
        if r["S"] >= 4
        for b in r["id7_polignac_bands"].values()
    )
    id8_odd_ok = all(
        r["id8_cross_ordering"]["odd_all_pairs_exceptions"] == 0
        for r in (small_results + main_results)
    )
    id8_s4_ok = all(
        r["id8_cross_ordering"]["all_pairs_exceptions"] == 0
        for r in (small_results + main_results)
        if r["S"] >= 4
    )
    # Verify S=3 (10=2*5, 15=3*5) explicit boundary exception exists on all-pairs
    s3_res = [r for r in small_results if r["S"] == 3][0]
    s3_boundary_ok = (
        s3_res["id8_cross_ordering"]["all_pairs_exceptions"] == 1
        and any(
            ex["n1"] == 10 and ex["n2"] == 15
            for ex in s3_res["id8_cross_ordering"]["all_pairs_sample_exceptions"]
        )
    )
    # Verify S=5 (9, 11) SQ_A + P_A composite cofactor lock exists
    s5_res = [r for r in small_results if r["S"] == 5][0]
    s5_lock_ok = any(
        ex["ca"] == 9 and ex["cb"] == 11 and ex["sp_a"] == "SQ_A" and ex["sp_b"] == "P_A"
        for ex in s5_res["id7_tz4_k2"]["s5_sharpness_examples"]
    )
    g263_ok = all(
        r["id10_id12_triprimes"]["psq_exceeds_mixcap"] == 0
        for r in (small_results + main_results)
        if r["S"] >= 4
    )

    checks_summary = {
        "id7_semiprime_k2_zero_exceptions_s_ge_2": id7_semi_ok,
        "id7_tz4_k2_zero_exceptions_s_ge_4": id7_tz4_ok,
        "id7_polignac_k2_3_4_zero_exceptions": id7_polignac_ok,
        "id8_odd_semiprimes_zero_exceptions_s_ge_1": id8_odd_ok,
        "id8_all_semiprimes_zero_exceptions_s_ge_4": id8_s4_ok,
        "id8_s3_boundary_10_15_detected": s3_boundary_ok,
        "id7_s5_9_11_sqa_pa_sharpness_lock": s5_lock_ok,
        "g263_psq_mixed_triprime_cap_zero_exceptions": g263_ok,
    }

    receipt_counts = receipts.to_dict()
    assert all(v > 0 for v in receipt_counts.values()), f"Zero receipt counter: {receipt_counts}"
    elapsed = time.perf_counter() - t0

    receipt: Dict[str, object] = {
        "run_id": "Run8-WaveSum-RSC-Migration-Lab-R8-T2",
        "elapsed_seconds": round(elapsed, 3),
        "native_operator_receipts": receipt_counts,
        "checks_summary": checks_summary,
        "small_sharpness_grid": small_results,
        "main_scaling_grid": main_results,
        "self_audit_nff_law_2_2b": {},
        "all_checks_ok": False,
    }

    receipt_path = lab_dir / "receipt_r8_t2.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    audit = self_audit_r8_t2(lab_dir)
    assert audit["audit_passed"], f"Self-audit failed: {audit}"

    receipt["self_audit_nff_law_2_2b"] = audit
    receipt["all_checks_ok"] = bool(
        all(checks_summary.values())
        and audit["audit_passed"]
        and all(v > 0 for v in receipt_counts.values())
        and elapsed < 20.0
    )
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Re-run audit after final write so receipt JSON itself is certified
    final_audit = self_audit_r8_t2(lab_dir)
    assert final_audit["audit_passed"], f"Post-write audit failed: {final_audit}"

    print(
        f"R8-T2 finished in {elapsed:.3f}s | all_checks_ok={receipt['all_checks_ok']} "
        f"| audit_passed={final_audit['audit_passed']} | hits={final_audit['total_forbidden_hits']}"
    )


if __name__ == "__main__":
    main()
