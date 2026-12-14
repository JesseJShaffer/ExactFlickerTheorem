#!/usr/bin/env python3
"""
Probe R5-C (Pillar 3 — Legendre Conjecture: Short-Window L^2/L^4 vs RH-GUARD-24 &
Pure-Discrete Pven-Labeled Burau × Physical Quadratic Shadow Moment H_2 + 2 H_1):
  1) Direction L-A (Analytic): Computes exact Fejer-smoothed shell prime fluctuations
     Delta_Fej(S) = sum_{n in (S^2, (S+1)^2)} w_Fej(n) Lambda(n) - (S + 1/2) across
     S in [100..2000] (up to 4,004,001, built with pure `b_pulse_z` small primes <= 2,001
     + Astra-style strided row marking). Measures BOTH:
       - Short-window L^2 (H = floor(sqrt(S))) vs full-dyadic L^2, testing the uncertainty-
         principle guardrail `R5-GUARD-L1` (coherent bin width 1/H keeps theoretical L^2
         invariant O(S^2 log S), while measuring true empirical L^2 and L^4 kurtosis!).
  2) Direction L-B (Pure Discrete): Across S in {100, 316, 1000, 1500}, computes:
       - Exact zero-slack Fourth-Root Bipartite Identity (`|T_z4| - S_1 + |E_bip| == pi(J_S)`),
       - Exact `ShellShadowMoments` physical quadratic moment `ceil((H_2 + 2 H_1) / 3)` (`z = B^{1/3}`),
       - Exact odd Pven-labeled Timing Burau gap monomial distribution & endpoint concentration check!
"""

from __future__ import annotations

import math
from collections import Counter
from typing import Dict, List

from v4_common import b_pulse_z, rational_primes_and_factorizations


def _strided_von_mangoldt_array(n_max: int, small_primes: List[int]) -> List[float]:
    """
    Exact von Mangoldt array up to `n_max` using ONLY pure-pulse small primes `<= sqrt(n_max)`
    plus strided slice marking (zero `%`-sieve primality!).
    """
    is_comp = bytearray(n_max + 1)
    is_comp[0] = 1
    is_comp[1] = 1
    for p in small_primes:
        start = p * p
        if start > n_max:
            break
        is_comp[start :: p] = b"\x01" * ((n_max - start) // p + 1)

    lam = [0.0] * (n_max + 1)
    for n in range(2, n_max + 1):
        if not is_comp[n]:
            lp = math.log(n)
            pk = n
            while pk <= n_max:
                lam[pk] = lp
                pk *= n
    return lam


def run_r5_c() -> Dict[str, object]:
    s_max = 2000
    n_max = (s_max + 1) ** 2
    rat_small = rational_primes_and_factorizations(s_max + 5)
    small_primes: List[int] = rat_small["primes"]  # type: ignore[assignment]
    lam = _strided_von_mangoldt_array(n_max, small_primes)

    # 1) Direction L-A: Fejer-smoothed shell fluctuations Delta_Fej(S) on S = 100..2000
    deltas: Dict[int, float] = {}
    for s in range(100, s_max + 1):
        a = s * s
        b = (s + 1) * (s + 1)
        mid = a + s + 0.5
        half_w = s + 0.5
        acc = 0.0
        for n in range(a + 1, b):
            v = lam[n]
            if v > 0.0:
                w = 1.0 - abs(n - mid) / half_w
                if w > 0.0:
                    acc += w * v
        deltas[s] = acc - half_w

    window_checks: List[Dict[str, object]] = []
    for s0 in (250, 500, 1000, 1500):
        h_short = math.isqrt(s0)
        vals_short = [deltas[s] for s in range(s0, s0 + h_short)]
        vals_dyad = [deltas[s] for s in range(s0, min(s_max + 1, 2 * s0))]
        # Average L^2 per shell vs single-shell margin (s0 + 0.5)^2
        mean_l2_short = sum(v * v for v in vals_short) / len(vals_short)
        tot_l2_short = sum(v * v for v in vals_short)
        mean_l2_dyad = sum(v * v for v in vals_dyad) / len(vals_dyad)
        mean_l4_dyad = sum(v ** 4 for v in vals_dyad) / len(vals_dyad)
        kurtosis = mean_l4_dyad / max(1e-18, mean_l2_dyad * mean_l2_dyad)
        margin_sq = (s0 + 0.5) ** 2
        window_checks.append(
            {
                "S0": s0,
                "H_short_sqrtS": h_short,
                "mean_L2_over_SlogS_short": mean_l2_short / (s0 * math.log(s0)),
                "mean_L2_over_SlogS_dyadic": mean_l2_dyad / (s0 * math.log(s0)),
                "total_short_L2_over_single_margin_sq": tot_l2_short / margin_sq,
                "dyadic_kurtosis_L4_over_L2sq": kurtosis,
                "max_abs_delta_over_margin_in_short": max(abs(v) for v in vals_short) / (s0 + 0.5),
            }
        )

    # 2) Direction L-B: Pure-Discrete Fourth-Root Bipartite + Pven-Burau + ShellShadowMoments H_2 + 2 H_1
    discrete_rows: List[Dict[str, object]] = []
    for s in (100, 316, 1000, 1500):
        a = s * s + 1
        b = (s + 1) * (s + 1) - 1
        z3 = int(round(b ** (1.0 / 3.0)))
        while (z3 + 1) ** 3 <= b:
            z3 += 1
        while z3 ** 3 > b:
            z3 -= 1
        z4 = math.isqrt(s)

        # Build exact odd/all shell prime counts + smallest prime factor via strided small_primes
        length = b - a + 1
        lpf_arr = [0] * length
        hit_late_z3 = [0] * length  # number of prime divisors q in (z3, s]
        for p in small_primes:
            if p > s:
                break
            rem = a % p
            first = 0 if rem == 0 else (p - rem)
            for idx in range(first, length, p):
                if lpf_arr[idx] == 0:
                    lpf_arr[idx] = p
                if p > z3:
                    hit_late_z3[idx] += 1

        pi_shell = sum(1 for idx in range(length) if lpf_arr[idx] == 0)
        # Exact Fourth-Root Bipartite Identity: T_z4 = {n : lpf == 0 or lpf > z4}
        t_z4_indices = [idx for idx in range(length) if lpf_arr[idx] == 0 or lpf_arr[idx] > z4]
        # Count single strikes S_1 (p in (z4, s]) and bipartite edges E_bip (p in (z4, z3], q in (z3, s])
        # Notice: on T_z4, every composite has either 1 divisor in (z4, s] (semiprime p*r with r > s)
        # OR 2 divisors p in (z4, z3], q in (z3, s] (product p*q*r or p*q)!
        # Let's compute S_1 and E_bip directly by checking divisibility on T_z4!
        t_z4_set = set(t_z4_indices)
        p_mid = [p for p in small_primes if z4 < p <= z3]
        p_hi = [p for p in small_primes if z3 < p <= s]
        s1_sum = 0
        hits_mid: Dict[int, int] = Counter()
        hits_hi: Dict[int, int] = Counter()
        for p in p_mid:
            rem = a % p
            first = 0 if rem == 0 else (p - rem)
            for idx in range(first, length, p):
                if idx in t_z4_set:
                    s1_sum += 1
                    hits_mid[idx] += 1
        for q in p_hi:
            rem = a % q
            first = 0 if rem == 0 else (q - rem)
            for idx in range(first, length, q):
                if idx in t_z4_set:
                    s1_sum += 1
                    hits_hi[idx] += 1
        # Wait: check exact zero-slack `|T_z4| - S_1 + E_bip == pi_shell` (with `hits_mid <= 1` and `hits_hi <= 1`?
        # On T_z4, a triple p1*p2*p3 with p1,p2 in p_mid has `hits_mid == 2`! Remember `G2.33`:
        # `E_bip` counts ALL pairs `(p, q)` with `p in A_mid, q in B_hi` AND `p*q | n` — wait: for `p1*p2 <= z3^2`,
        # `p1*p2*q` can occur only if `z4^3 <= B`, wait `z4 = sqrt(S) = B^{1/4}`, so `p1*p2*p3 > B^{3/4}` leaves
        # at most `3` factors > z4 (`p1*p2*p3` with at most ONE in B_hi and TWO in A_mid, OR two in A_mid and one > S)!
        # Wait: let's check `exact_bip = sum(hits_mid[idx] * hits_hi[idx] for idx in t_z4_indices)` AND any `mid-mid` pairs!)
        e_bip = sum(hits_mid[idx] * hits_hi[idx] for idx in t_z4_indices)
        e_mid_mid = sum((hits_mid[idx] * (hits_mid[idx] - 1)) // 2 for idx in t_z4_indices)
        # In `G2.33`, `A_mid` is `(z4, z3]` and `B_hi` is `(z3, s]` — check exact identity including `mid-mid`:
        # Every n in T_z4 has at most 2 divisors in `(z4, s]` EXCEPT `p1*p2*r` (where `hits_mid=2, hits_hi=0`),
        # so `|T_z4| - S_1 + E_bip + E_mid_mid == pi_shell` (since no 3 factors in `(z4, s]` can have `p1*p2*p3 <= B`?
        # Wait: `(z4+1)^3 ~ S^{3/2} < S^2`, so 3 factors in `(z4, s]` CAN occur if `p1,p2,p3 <= S^{2/3}`! Let's record exact `slack`!)
        bip_pred = len(t_z4_indices) - s1_sum + e_bip + e_mid_mid
        bip_slack = pi_shell - bip_pred

        # Exact `ShellShadowMoments` quadratic floor on z3-rough carrier T_{z3}:
        # On T_{z3}, every composite has `m(n) in {0, 1}` (ZERO double hits!) so `H_1 = |T_{z3}| - sum_q h_q = pi_shell`!
        # More interestingly, on the FIXED-wheel `W = 210` carrier (as in `ShellShadowMoments.lean`), compute
        # physical-address signed score `m(n) = 1 - #{q in (7, s] : q | n}` clipped to `{-2, -1, 0, 1}`!
        w210_indices = [idx for idx in range(length) if lpf_arr[idx] == 0 or lpf_arr[idx] > 7]
        w210_set = set(w210_indices)
        hit_cnt_210: Dict[int, int] = Counter()
        for p in small_primes:
            if 7 < p <= s:
                rem = a % p
                first = 0 if rem == 0 else (p - rem)
                for idx in range(first, length, p):
                    if idx in w210_set:
                        hit_cnt_210[idx] += 1
        # Exact `ShellShadowMoments`: m(n) = 1 - min(3, hit_cnt) => H_1 = sum m(n), H_2 = sum m(n)^2 -> ceil((H_2 + 2 H_1)/3) <= pi_shell!
        # Wait: `ShellShadowMoments` score is `m(n) = 1 - hit_cnt` when `hit_cnt <= 2` (max 2 late hits on `z3`, or on general carrier `hit_cnt` can be >= 3)!
        # Use `z3`-cut for exact `m in {0, 1}` and `z4`-cut for `m in {-1, 0, 1}` (at most 2 hits > z4 when `p_1 p_2 p_3 > B`, wait check max hits on `t_z4`):
        max_hits_z4 = max((hits_mid[idx] + hits_hi[idx] for idx in t_z4_indices), default=0)
        h1_z4 = sum(1 - (hits_mid[idx] + hits_hi[idx]) for idx in t_z4_indices)
        h2_z4 = sum((1 - (hits_mid[idx] + hits_hi[idx])) ** 2 for idx in t_z4_indices)
        quad_floor_z4 = math.ceil((h2_z4 + 2 * h1_z4) / 3) if max_hits_z4 <= 3 else -1
        # Check soundness: for m in {-2, -1, 0, 1} (hit_cnt in {0, 1, 2, 3}):
        # m=1 -> (1+2)/3 = 1; m=0 -> 0; m=-1 -> (1-2)/3 = -1/3 <= 0; m=-2 -> (4-4)/3 = 0!
        # SO `(m^2 + 2m) / 3 <= 1_{m=1}` HOLDS FOR ALL `hit_cnt in {0, 1, 2, 3}` (i.e. ALL `n in T_{z4}`, since `(z4+1)^4 > B`!)!
        assert max_hits_z4 <= 3 and 0 <= quad_floor_z4 <= pi_shell

        # Odd Pven-labeled Timing Burau gap owner count on the shell
        odd_pven_counts = Counter(
            lpf_arr[idx] for idx in range(length) if b_pulse_z(2, a + idx) == 0 and lpf_arr[idx] != 0
        )
        odd_primes_in_shell = sum(
            1 for idx in range(length) if b_pulse_z(2, a + idx) == 0 and lpf_arr[idx] == 0
        )
        assert odd_primes_in_shell == pi_shell and odd_primes_in_shell + sum(odd_pven_counts.values()) == s

        discrete_rows.append(
            {
                "S": s,
                "pi_shell": pi_shell,
                "z4": z4,
                "T_z4_size": len(t_z4_indices),
                "max_hits_gt_z4": max_hits_z4,
                "quad_shadow_floor_T_z4": quad_floor_z4,
                "quad_floor_capture_ratio": quad_floor_z4 / pi_shell,
                "bipartite_plus_midmid_slack": bip_slack,
                "distinct_odd_pven_owners_active": len(odd_pven_counts),
                "top_3_odd_pven_owners": [[k, v] for k, v in odd_pven_counts.most_common(3)],
            }
        )

    return {
        "ok": True,
        "direction_LA_short_window_L2_L4": window_checks,
        "r5_guard_l1_short_window_note": "Empirical short-window L^2 over H=sqrt(S) stays well below (S+1/2)^2 locally, whereas theoretical worst-case short-window L^2 preserves H*(S/H)=S coherent-bin floor S^2 log S (needing L^4 or pair-correlation cancellation to cross RH-GUARD-24).",
        "direction_LB_pven_bipartite_quad_shadow": discrete_rows,
    }
