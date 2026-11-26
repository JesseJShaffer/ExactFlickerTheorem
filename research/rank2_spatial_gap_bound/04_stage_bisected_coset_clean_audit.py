#!/usr/bin/env python3
"""
04_stage_bisected_coset_clean_audit.py
Research Path Step 4 (Pre-Formalization Verification):
Stage-s Coset-Clean Bisection (#039) + Power-Free Lane Bisection (#071)
+ Dual-Bandpass P-ven V2 (DynMid (p_s, B^(1/3)] + BP2 (B^(1/3), sqrt(B)])
+ Squarorial Second-Timing Offset Lock (#037) & Stage 5 wOrth Parseval (#053).

Key Fix vs Scripts 1-3:
- Immediately bisects every window J = [lo, hi] via #039:
      J = wheelEliminatedSlice(W_s, J)  ⊔  roughCosetSlice(W_s, J)
- ZERO Coset pollution: wheelEliminatedSlice(W_s, J) is discarded BEFORE computing
  DynMid kills, BP2 raw strikes, BP2 redundancy, wOrth comb sums, or Parseval E_2.
- Separates scale-invariant (B^(1/3), B^(1/2)] root ratio from scale-evolving
  Stage-s external dynamics (p_s, B^(1/2)] on roughCosetSlice(W_s, J).
- Verifies #071 Power-Free unit-lane conservation and zero pure-power leakage.

Strict 5UP / S1-Dextop Rules:
- Pure P-ven V2 Wave-Segment prime engine (zero Eratosthenes sieves)
- Exact integer arithmetic for all bisections, power-free masks, and timing locks
- Multiprocessing with os.nice(5), default --workers 6
- Substantive JSON + CSV logging
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import csv
import json
import math
import os
from pathlib import Path
import time
from typing import Dict, List, Tuple


# ============================================================================
# 1. P-ven V2 Wave-Segment Prime Horizon, Exact Roots & Stage-s Primorials
# ============================================================================
def primorial_bootstrap_210() -> Tuple[int, List[int], List[int]]:
    W = 2
    U_W = [1]
    primes = [2]
    for _ in range(3):
        q = U_W[1] if len(U_W) > 1 else W + 1
        inv_W = pow(W, -1, q)
        U_W = sorted(
            a + j * W
            for a in U_W
            for j in range(q)
            if j != ((-a * inv_W) % q)
        )
        W *= q
        primes.append(q)
    ext = [u for u in U_W if 1 < u < 20]
    comp = {p1 * p2 for i, p1 in enumerate(ext) for p2 in ext[i:] if p1 * p2 < W}
    primes.extend(u for u in U_W if u > 1 and u not in comp)
    return W, U_W, primes


def wave_horizon_primes(limit: int) -> List[int]:
    W, U_W, base_primes = primorial_bootstrap_210()
    if limit < W:
        return [p for p in base_primes if p <= limit]
    root_lim = math.isqrt(limit)
    active_owners = [p for p in wave_horizon_primes(root_lim) if p > 7]
    max_wave_X = limit // W
    rail_struck = [bytearray(max_wave_X + 1) for _ in range(len(U_W))]
    for q in active_owners:
        inv_W = pow(W, -1, q)
        q_sq = q * q
        for r_idx, u in enumerate(U_W):
            rail = rail_struck[r_idx]
            x_phase = (-u * inv_W) % q
            x_sq_min = max(1, (q_sq - u + W - 1) // W)
            x_first = x_sq_min + ((x_phase - x_sq_min) % q)
            if x_first <= max_wave_X:
                cnt = (max_wave_X - x_first) // q + 1
                rail[x_first : max_wave_X + 1 : q] = b"\x01" * cnt
    primes = list(base_primes)
    for X in range(1, max_wave_X + 1):
        base_val = X * W
        for r_idx, u in enumerate(U_W):
            if not rail_struck[r_idx][X]:
                val = base_val + u
                if val <= limit:
                    primes.append(val)
    return primes


def iroot(n: int, e: int) -> int:
    if n <= 0:
        return 0
    if e == 2:
        return math.isqrt(n)
    x = int(round(n ** (1.0 / e)))
    while (x + 1) ** e <= n:
        x += 1
    while x ** e > n:
        x -= 1
    return x


def stage_primorial_info(s: int) -> Tuple[List[int], int, int]:
    """
    Symbolic Stage-s Primorial Tower (#039): returns (stage_primes, p_s, W_s = P_s#).
    s=4 -> 210, s=5 -> 2310, s=6 -> 30030, s=7 -> 510510, s=8 -> 9699690.
    """
    base = wave_horizon_primes(100)
    ps = base[:s]
    W = 1
    for p in ps:
        W *= p
    return ps, ps[-1], W


def is_qr_mod_prime(a: int, p: int) -> bool:
    if p == 2:
        return (a & 1) == 1
    r = a % p
    if r == 0:
        return False
    return pow(r, (p - 1) // 2, p) == 1


def is_cube_mod_prime(a: int, p: int) -> bool:
    if p == 2 or p == 3:
        return (a % p) != 0
    r = a % p
    if r == 0:
        return False
    g = math.gcd(3, p - 1)
    if g == 1:
        return True
    return pow(r, (p - 1) // g, p) == 1


def is_power_free_lane(n: int, stage_primes: List[int]) -> bool:
    """
    Fast CRT check for #071 `powerFreeUnitLanes W_s`:
    n (coprime to W_s) is power-free iff it is neither a QR nor a cube mod W_s.
    """
    if all(is_qr_mod_prime(n, p) for p in stage_primes):
        return False
    if all(is_cube_mod_prime(n, p) for p in stage_primes):
        return False
    return True


def exact_power_free_fraction_q(stage_primes: List[int]) -> float:
    odd_ps = [p for p in stage_primes if p > 2]
    qr_div = 1 << len(odd_ps)
    cb_div = 1
    sixth_div = 1
    for p in odd_ps:
        cb_div *= math.gcd(3, p - 1)
        sixth_div *= math.gcd(6, p - 1)
    return 1.0 - (1.0 / qr_div) - (1.0 / cb_div) + (1.0 / sixth_div)


# ============================================================================
# 2. Part 1: Stage-Bisected Coset-Clean Audit on Record Gaps
# ============================================================================
def audit_record_gap_stage_bisected(
    label: str,
    lo: int,
    hi: int,
    stage_s: int,
    odd_primes_root: List[int],
) -> Dict[str, object]:
    x0 = lo if (lo & 1) == 1 else lo + 1
    stage_primes, p_s, W_s = stage_primorial_info(stage_s)
    z3 = iroot(hi, 3)
    s2 = math.isqrt(hi)

    odd_all = list(range(x0, hi + 1, 2))
    rough = [n for n in odd_all if math.gcd(n, W_s) == 1]
    coset_dead = len(odd_all) - len(rough)

    # #071 Power-Free split on roughCosetSlice(W_s)
    rough_pf_flags = [is_power_free_lane(n, stage_primes) for n in rough]
    rough_pf_cnt = sum(1 for f in rough_pf_flags if f)
    rough_pb_cnt = len(rough) - rough_pf_cnt

    # Assert zero squares or cubes in powerFreeUnitLanes (#071 invariant)
    for n, is_pf in zip(rough, rough_pf_flags):
        if is_pf:
            rt2 = math.isqrt(n)
            rt3 = iroot(n, 3)
            assert rt2 * rt2 != n, f"#071 violation: square {n} in powerFreeUnitLanes!"
            assert rt3 * rt3 * rt3 != n, f"#071 violation: cube {n} in powerFreeUnitLanes!"

    p_dyn_mid = [p for p in odd_primes_root if p_s < p <= z3]
    p_bp2 = [p for p in odd_primes_root if z3 < p <= s2]

    # DynMid (p_s < p <= z3) evaluated STRICTLY on roughCosetSlice(W_s)
    dyn_mid_dead = [False] * len(rough)
    for i, n in enumerate(rough):
        for p in p_dyn_mid:
            if p * p <= n and (n % p) == 0:
                dyn_mid_dead[i] = True
                break

    rz_indices = [i for i, d in enumerate(dyn_mid_dead) if not d]
    dyn_mid_kills = len(rough) - len(rz_indices)
    rz_pf_cnt = sum(1 for i in rz_indices if rough_pf_flags[i])

    # BP2 (z3 < q <= s2) evaluated STRICTLY on roughCosetSlice(W_s) (ZERO Coset pollution!)
    bp2_hits_on_rough = 0
    bp2_redundant_dynmid = 0
    bp2_on_rz_strikes = 0
    bp2_slot_mult_rz: Dict[int, int] = {}
    bp2_active_channels_rz: List[Tuple[int, int]] = []
    bp2_active_channels_rough: List[Tuple[int, int]] = []

    rough_pos = {n: idx for idx, n in enumerate(rough)}
    n_odd_span = (hi - x0) // 2 + 1
    for q in p_bp2:
        q_sq = q * q
        idx0 = (q_sq - x0) // 2 if x0 <= q_sq else (((-x0) * ((q + 1) >> 1)) % q)
        if idx0 >= n_odd_span:
            continue
        h_rough_q = 0
        h_rz_q = 0
        for step_idx in range(idx0, n_odd_span, q):
            val = x0 + 2 * step_idx
            r_idx = rough_pos.get(val)
            if r_idx is None:
                continue
            bp2_hits_on_rough += 1
            h_rough_q += 1
            if dyn_mid_dead[r_idx]:
                bp2_redundant_dynmid += 1
            else:
                bp2_on_rz_strikes += 1
                h_rz_q += 1
                bp2_slot_mult_rz[r_idx] = bp2_slot_mult_rz.get(r_idx, 0) + 1
        if h_rough_q > 0:
            bp2_active_channels_rough.append((q, h_rough_q))
        if h_rz_q > 0:
            bp2_active_channels_rz.append((q, h_rz_q))

    rz_total = len(rz_indices)
    bp2_distinct_rz = len(bp2_slot_mult_rz)
    bp2_overlap_rz = bp2_on_rz_strikes - bp2_distinct_rz
    primes_surviving = rz_total - bp2_distinct_rz

    harm_dyn_mid = sum(1.0 / p for p in p_dyn_mid)
    harm_bp2 = sum(1.0 / q for q in p_bp2)
    quad_bp2 = sum(1.0 / (q * q) for q in p_bp2)
    harm_ext_total = harm_dyn_mid + harm_bp2

    dyn_mid_euler_surv = 1.0
    for p in p_dyn_mid:
        dyn_mid_euler_surv *= (1.0 - 1.0 / p)
    n_rough = len(rough)
    exp_rz_from_rough = n_rough * dyn_mid_euler_surv

    e2_on_rough = (
        sum(h * h for _, h in bp2_active_channels_rough)
        - 2.0 * n_rough * sum(h / q for q, h in bp2_active_channels_rough)
        + (n_rough * n_rough) * quad_bp2
    )
    e2_on_rz = (
        sum(h * h for _, h in bp2_active_channels_rz)
        - 2.0 * rz_total * sum(h / q for q, h in bp2_active_channels_rz)
        + (rz_total * rz_total) * quad_bp2
    )

    clean_bp2_redund = (bp2_redundant_dynmid / bp2_hits_on_rough) if bp2_hits_on_rough > 0 else 0.0
    bp2_share_of_rough = (bp2_distinct_rz / n_rough) if n_rough > 0 else 0.0
    dynmid_surv_obs = (rz_total / n_rough) if n_rough > 0 else 0.0

    return {
        "label": label,
        "stage_s": stage_s,
        "p_s": p_s,
        "W_s": W_s,
        "odd_slots_raw": len(odd_all),
        "coset_dead_stripped": coset_dead,
        "rough_carrier_card": n_rough,
        "rough_power_free": rough_pf_cnt,
        "rough_power_bearing": rough_pb_cnt,
        "theo_power_free_pct": round(100.0 * exact_power_free_fraction_q(stage_primes), 2),
        "z3_cbrt": z3,
        "s2_sqrt": s2,
        "dyn_mid_kills": dyn_mid_kills,
        "rz_total": rz_total,
        "rz_power_free": rz_pf_cnt,
        "dyn_mid_surv_obs": round(dynmid_surv_obs, 4),
        "dyn_mid_surv_euler": round(dyn_mid_euler_surv, 4),
        "exp_rz_from_rough": round(exp_rz_from_rough, 2),
        "bp2_hits_on_rough_clean": bp2_hits_on_rough,
        "bp2_redundant_dynmid": bp2_redundant_dynmid,
        "bp2_clean_redund_pct": round(100.0 * clean_bp2_redund, 2),
        "bp2_orthogonal_closures": bp2_distinct_rz,
        "bp2_overlap_rz": bp2_overlap_rz,
        "bp2_share_of_rough_pct": round(100.0 * bp2_share_of_rough, 2),
        "primes_surviving": primes_surviving,
        "harm_ext_total_ps_to_sqrt": round(harm_ext_total, 4),
        "harm_bp2_z3_to_sqrt": round(harm_bp2, 4),
        "e2_on_rough_per_slot": round(e2_on_rough / n_rough, 4) if n_rough > 0 else 0.0,
        "e2_on_rz_per_slot": round(e2_on_rz / rz_total, 4) if rz_total > 0 else 0.0,
    }


def _init_worker() -> None:
    try:
        os.nice(5)
    except OSError:
        pass


# ============================================================================
# 3. Part 2 Worker: Multi-Scale Coset-Clean Sliding Sweep (Fixed Stage s)
# ============================================================================
def _worker_clean_stage_sliding_sweep(task: Dict[str, object]) -> Dict[str, object]:
    start_X = int(task["start_X"])
    span = int(task["span"])
    stage_s = int(task["stage_s"])
    widths_odd: List[int] = list(task["widths_odd"])  # type: ignore[arg-type]

    stage_primes, p_s, W_s = stage_primorial_info(stage_s)
    x0 = start_X if (start_X & 1) == 1 else start_X + 1
    hi_X = x0 + 2 * (span // 2)
    n_slots = (hi_X - x0) // 2 + 1
    z3 = iroot(hi_X, 3)
    s2 = math.isqrt(hi_X)

    primes = wave_horizon_primes(s2)
    p_coset = [p for p in stage_primes if p >= 3]
    p_dyn_mid = [p for p in primes if p_s < p <= z3]
    p_bp2 = [p for p in primes if z3 < p <= s2]

    # Step A: #039 Bisection — strip Coset-dead slots FIRST
    coset_dead = bytearray(n_slots)
    for p in p_coset:
        idx0 = ((-x0) * ((p + 1) >> 1)) % p
        cnt = (n_slots - 1 - idx0) // p + 1
        coset_dead[idx0::p] = b"\x01" * cnt

    # Step B: Dynamical Middle (p_s < p <= z3) strictly on rough carrier
    dyn_mid_dead = bytearray(n_slots)
    for p in p_dyn_mid:
        p_sq = p * p
        idx0 = (p_sq - x0) // 2 if x0 <= p_sq else (((-x0) * ((p + 1) >> 1)) % p)
        if idx0 < n_slots:
            for idx in range(idx0, n_slots, p):
                if coset_dead[idx] == 0:
                    dyn_mid_dead[idx] = 1

    # Step C: BP2 (z3 < q <= s2) strictly on rough carrier (ZERO Coset pollution!)
    bp2_rough_raw_cnt = bytearray(n_slots)
    bp2_rz_hit = bytearray(n_slots)
    for q in p_bp2:
        q_sq = q * q
        idx0 = (q_sq - x0) // 2 if x0 <= q_sq else (((-x0) * ((q + 1) >> 1)) % q)
        if idx0 < n_slots:
            for idx in range(idx0, n_slots, q):
                if coset_dead[idx] == 0:
                    if bp2_rough_raw_cnt[idx] < 255:
                        bp2_rough_raw_cnt[idx] += 1
                    if dyn_mid_dead[idx] == 0:
                        bp2_rz_hit[idx] = 1

    pref_rough = [0] * (n_slots + 1)
    pref_rz = [0] * (n_slots + 1)
    pref_pr = [0] * (n_slots + 1)
    pref_bp2_rough_raw = [0] * (n_slots + 1)
    pref_bp2_rz = [0] * (n_slots + 1)
    for i in range(n_slots):
        is_rough = 1 if coset_dead[i] == 0 else 0
        is_rz = 1 if (is_rough and dyn_mid_dead[i] == 0) else 0
        is_bp2_rz = bp2_rz_hit[i]
        is_pr = 1 if (is_rz and is_bp2_rz == 0) else 0
        pref_rough[i + 1] = pref_rough[i] + is_rough
        pref_rz[i + 1] = pref_rz[i] + is_rz
        pref_pr[i + 1] = pref_pr[i] + is_pr
        pref_bp2_rough_raw[i + 1] = pref_bp2_rough_raw[i] + bp2_rough_raw_cnt[i]
        pref_bp2_rz[i + 1] = pref_bp2_rz[i] + is_bp2_rz

    dyn_mid_euler_surv = 1.0
    for p in p_dyn_mid:
        dyn_mid_euler_surv *= (1.0 - 1.0 / p)
    harm_ext_total = sum(1.0 / p for p in p_dyn_mid) + sum(1.0 / q for q in p_bp2)

    ln_sq = math.log(x0) ** 2
    rows: List[Dict[str, object]] = []
    for w_odd in widths_odd:
        if w_odd > n_slots:
            continue
        total_wins = n_slots - w_odd + 1
        sum_rough = 0
        sum_rz = 0
        sum_pr = 0
        sum_bp2_raw = 0
        sum_bp2_rz = 0
        min_pr = 10**9
        min_dynmid_surv = 9.0
        max_bp2_over_rough = -1.0
        max_ext_kill_over_rough = -1.0

        for i in range(total_wins):
            j = i + w_odd
            r_c = pref_rough[j] - pref_rough[i]
            rz_c = pref_rz[j] - pref_rz[i]
            pr_c = pref_pr[j] - pref_pr[i]
            b2r = pref_bp2_rough_raw[j] - pref_bp2_rough_raw[i]
            b2z = pref_bp2_rz[j] - pref_bp2_rz[i]

            sum_rough += r_c
            sum_rz += rz_c
            sum_pr += pr_c
            sum_bp2_raw += b2r
            sum_bp2_rz += b2z
            if pr_c < min_pr:
                min_pr = pr_c
            if r_c > 0:
                dms = rz_c / r_c
                if dms < min_dynmid_surv:
                    min_dynmid_surv = dms
                b2_share = b2z / r_c
                if b2_share > max_bp2_over_rough:
                    max_bp2_over_rough = b2_share
                ext_kill = (r_c - pr_c) / r_c
                if ext_kill > max_ext_kill_over_rough:
                    max_ext_kill_over_rough = ext_kill

        mean_dynmid_surv = sum_rz / max(1, sum_rough)
        mean_clean_bp2_redund = (sum_bp2_raw - sum_bp2_rz) / max(1, sum_bp2_raw)
        mean_bp2_over_rough = sum_bp2_rz / max(1, sum_rough)
        mean_pr_over_rough = sum_pr / max(1, sum_rough)

        rows.append({
            "stage_s": stage_s,
            "p_s": p_s,
            "scale_start": start_X,
            "z3_cbrt": z3,
            "s2_sqrt": s2,
            "harm_ext_ps_to_sqrt": round(harm_ext_total, 4),
            "window_int_width": 2 * w_odd,
            "width_over_ln2": round((2 * w_odd) / ln_sq, 4),
            "mean_rough_slots": round(sum_rough / total_wins, 2),
            "dyn_mid_surv_euler_pct": round(100.0 * dyn_mid_euler_surv, 2),
            "mean_dynmid_surv_pct": round(100.0 * mean_dynmid_surv, 2),
            "min_dynmid_surv_pct": round(100.0 * min_dynmid_surv, 2),
            "clean_bp2_redund_pct": round(100.0 * mean_clean_bp2_redund, 2),
            "mean_bp2_over_rough_pct": round(100.0 * mean_bp2_over_rough, 2),
            "max_bp2_over_rough_pct": round(100.0 * max_bp2_over_rough, 2),
            "mean_primes_over_rough_pct": round(100.0 * mean_pr_over_rough, 2),
            "max_ext_kill_over_rough_pct": round(100.0 * max_ext_kill_over_rough, 2),
            "min_primes_observed": min_pr,
        })

    return {"stage_s": stage_s, "scale_start": start_X, "rows": rows}


# ============================================================================
# 4. Part 3 Worker: Coset-Clean Squarorial Second-Timing Trajectory Audit
# ============================================================================
def _worker_clean_squarorial_trajectory(task: Dict[str, object]) -> Dict[str, object]:
    label = str(task["label"])
    x0_base = int(task["x0"])
    n_slots = int(task["n_slots"])
    stage_s = int(task["stage_s"])
    n_steps = int(task["n_steps"])

    stage_primes, p_s, W_s = stage_primorial_info(stage_s)
    Sq_s = W_s * W_s
    odd_stage = [p for p in stage_primes if p >= 3]

    max_hi = x0_base + (n_steps - 1) * Sq_s + 2 * (n_slots - 1)
    odd_primes_root = [p for p in wave_horizon_primes(math.isqrt(max_hi) + 10) if p >= 3]

    rough_offsets = [i for i in range(n_slots) if math.gcd(x0_base + 2 * i, W_s) == 1]
    pf_offsets = [i for i in rough_offsets if is_power_free_lane(x0_base + 2 * i, stage_primes)]
    sig2_base = tuple(((x0_base // p) % p) for p in odd_stage)

    def eval_clean_slice(x0: int) -> Tuple[int, int, int, int, float]:
        assert tuple(((x0 // p) % p) for p in odd_stage) == sig2_base
        hi = x0 + 2 * (n_slots - 1)
        z3 = iroot(hi, 3)
        s2 = math.isqrt(hi)

        rough_vals = [x0 + 2 * i for i in rough_offsets]
        assert all(math.gcd(v, W_s) == 1 for v in rough_vals)
        if pf_offsets:
            assert is_power_free_lane(x0 + 2 * pf_offsets[0], stage_primes)

        dyn_dead = [False] * len(rough_vals)
        bp2_raw_rough = 0
        bp2_rz_hits = 0
        bp2_active_inv_q = 0.0
        quad_bp2 = 0.0

        val_to_ridx = {v: idx for idx, v in enumerate(rough_vals)}
        for q in odd_primes_root:
            if q <= p_s:
                continue
            if q > s2:
                break
            q_sq = q * q
            idx0 = (q_sq - x0) // 2 if x0 <= q_sq else (((-x0) * ((q + 1) >> 1)) % q)
            if q <= z3:
                if idx0 < n_slots:
                    for step_idx in range(idx0, n_slots, q):
                        r_idx = val_to_ridx.get(x0 + 2 * step_idx)
                        if r_idx is not None:
                            dyn_dead[r_idx] = True
            else:
                inv_q = 1.0 / q
                quad_bp2 += inv_q * inv_q
                if idx0 < n_slots:
                    h_rz_q = 0
                    for step_idx in range(idx0, n_slots, q):
                        r_idx = val_to_ridx.get(x0 + 2 * step_idx)
                        if r_idx is not None:
                            bp2_raw_rough += 1
                            if not dyn_dead[r_idx]:
                                bp2_rz_hits += 1
                                h_rz_q += 1
                    if h_rz_q > 0:
                        bp2_active_inv_q += h_rz_q * inv_q

        rz = sum(1 for d in dyn_dead if not d)
        primes_cnt = rz - bp2_rz_hits
        e2_rz = bp2_rz_hits - 2.0 * rz * bp2_active_inv_q + (rz * rz) * quad_bp2
        return rz, bp2_raw_rough, bp2_rz_hits, primes_cnt, (e2_rz / rz if rz > 0 else 0.0)

    rz0, b2raw0, b2rz0, pr0, e20 = eval_clean_slice(x0_base)

    rz_list: List[int] = []
    b2raw_list: List[int] = []
    b2rz_list: List[int] = []
    pr_list: List[int] = []
    e2_list: List[float] = []
    zero_pr = 0

    for t in range(1, n_steps):
        rz_t, b2raw_t, b2rz_t, pr_t, e2_t = eval_clean_slice(x0_base + t * Sq_s)
        rz_list.append(rz_t)
        b2raw_list.append(b2raw_t)
        b2rz_list.append(b2rz_t)
        pr_list.append(pr_t)
        e2_list.append(e2_t)
        if pr_t == 0:
            zero_pr += 1

    steps = n_steps - 1
    n_rough = len(rough_offsets)
    clean_redund_mean = sum((r - z) for r, z in zip(b2raw_list, b2rz_list)) / max(1, sum(b2raw_list))
    return {
        "label": label,
        "stage_s": stage_s,
        "p_s": p_s,
        "W_s": W_s,
        "Sq_s": Sq_s,
        "raw_odd_slots": n_slots,
        "locked_rough_slots": n_rough,
        "locked_power_free_slots": len(pf_offsets),
        "steps_tested": steps,
        "t0_rz": rz0,
        "t0_bp2_raw_rough": b2raw0,
        "t0_bp2_rz": b2rz0,
        "t0_primes": pr0,
        "t0_e2_over_rz": round(e20, 4),
        "sq_rz_mean": round(sum(rz_list) / steps, 2),
        "sq_dynmid_surv_mean_pct": round(100.0 * (sum(rz_list) / steps) / n_rough, 2),
        "sq_bp2_raw_rough_mean": round(sum(b2raw_list) / steps, 2),
        "sq_bp2_rz_mean": round(sum(b2rz_list) / steps, 2),
        "sq_clean_bp2_redund_pct": round(100.0 * clean_redund_mean, 2),
        "sq_bp2_over_rough_mean_pct": round(100.0 * (sum(b2rz_list) / steps) / n_rough, 2),
        "sq_primes_mean": round(sum(pr_list) / steps, 2),
        "sq_primes_min": min(pr_list),
        "sq_zero_prime_steps": zero_pr,
        "sq_e2_over_rz_mean": round(sum(e2_list) / steps, 4),
        "sq_e2_over_rz_max": round(max(e2_list), 4),
    }


RECORD_GAPS: List[Tuple[str, int, int]] = [
    ("Record_g112_6d", 370_261, 370_373),
    ("Record_g148_7d", 2_010_733, 2_010_881),
    ("Record_g222_9d", 122_164_747, 122_164_969),
    ("Record_g282_9d", 436_273_009, 436_273_291),
    ("Record_g540_12d", 738_832_927_927, 738_832_928_467),
]

SQ_TRAJECTORIES: List[Tuple[str, int, int, int]] = [
    ("Gap112_Stage4_Sq4", 370_263,         55, 4),
    ("Gap148_Stage4_Sq4", 2_010_735,       73, 4),
    ("Gap222_Stage5_Sq5", 122_164_749,    110, 5),
    ("Gap282_Stage5_Sq5", 436_273_011,    140, 5),
    ("Gap540_Stage5_Sq5", 738_832_927_929,269, 5),
    ("Gap540_Stage6_Sq6", 738_832_927_929,269, 6),
]


def main() -> None:
    parser = argparse.ArgumentParser(
        description="5UP Step 4: Stage-s Coset-Clean Bisection (#039 + #071) & Squarorial Audit"
    )
    parser.add_argument("--self-test", action="store_true", help="Fast verification excluding 12d Gap-540")
    parser.add_argument("--sweep-span", type=int, default=500_000, help="Sliding sweep span per scale")
    parser.add_argument("--sq-steps", type=int, default=150, help="Squarorial timing steps per trajectory")
    parser.add_argument("--workers", type=int, default=min(6, os.cpu_count() or 4))
    parser.add_argument("--out-dir", type=Path, default=Path("."))
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    # ------------------------------------------------------------------
    # PART 1: Record Gaps Stage-Bisection Ladder (s = 4..8)
    # ------------------------------------------------------------------
    bench = RECORD_GAPS[:-1] if args.self_test else RECORD_GAPS
    max_hi = max(pr for _, _, pr in bench)
    odd_primes_root = [p for p in wave_horizon_primes(math.isqrt(max_hi) + 10) if p >= 3]

    part1_rows: List[Dict[str, object]] = []
    print("=== [PART 1] COSET-CLEAN STAGE BISECTION (#039 + #071) ON RECORD GAPS ===")
    stages_p1 = [4, 6, 8] if args.self_test else [4, 5, 6, 7, 8]
    for lbl, pl, pr in bench:
        for s in stages_p1:
            r = audit_record_gap_stage_bisected(lbl, pl + 2, pr - 2, s, odd_primes_root)
            assert r["primes_surviving"] == 0 and r["bp2_overlap_rz"] == 0
            part1_rows.append(r)
            if s in (4, 6, 8):
                print(
                    f"  {lbl:15s} s={s} (P_{s}#={r['W_s']:>9,}) | Dead={r['coset_dead_stripped']:3d} "
                    f"Rough={r['rough_carrier_card']:3d} (PF={r['rough_power_free']:2d}) -> DynMidKill={r['dyn_mid_kills']:3d} "
                    f"|R_z|={r['rz_total']:2d} | CleanBP2: Raw={r['bp2_hits_on_rough_clean']:2d} "
                    f"Redund={r['bp2_clean_redund_pct']:5.1f}% BP2/Rough={r['bp2_share_of_rough_pct']:4.1f}% "
                    f"| HarmExt={r['harm_ext_total_ps_to_sqrt']:.3f}"
                )

    # ------------------------------------------------------------------
    # PART 2: Multi-Scale Coset-Clean Sliding Sweep (Stage 6 & Stage 7)
    # ------------------------------------------------------------------
    anchors = [100_000, 1_000_000] if args.self_test else [100_000, 1_000_000, 10_000_000, 100_000_000, 1_000_000_000]
    span = 40_000 if args.self_test else args.sweep_span
    sweep_stages = [6] if args.self_test else [6, 7]

    sweep_tasks = []
    for st in sweep_stages:
        for a in anchors:
            ln_a = math.log(a)
            w_odds = sorted({
                max(10, int(round(0.25 * ln_a * ln_a))),
                max(15, int(round(0.50 * ln_a * ln_a))),
                max(25, int(round(1.00 * ln_a * ln_a))),
                max(40, int(round(1.50 * ln_a * ln_a))),
            })
            sweep_tasks.append({"start_X": a, "span": span, "stage_s": st, "widths_odd": w_odds})

    sweep_res: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_clean_stage_sliding_sweep, t) for t in sweep_tasks]):
            sweep_res.append(fut.result())
    sweep_res.sort(key=lambda r: (int(r["stage_s"]), int(r["scale_start"])))

    part2_flat: List[Dict[str, object]] = []
    print("\n=== [PART 2] NON-FLAT SCALE EVOLUTION ON COSET-CLEAN ROUGH CARRIER (STAGE 6 & STAGE 7) ===")
    for item in sweep_res:
        st = int(item["stage_s"])
        a = int(item["scale_start"])
        rows = item["rows"]
        r0 = rows[0]
        print(
            f"  Stage s={st} (p_s={r0['p_s']}) | Scale X={a:>13,} (z3={r0['z3_cbrt']:4d}, "
            f"HarmExt(p_s..sqrt)={r0['harm_ext_ps_to_sqrt']:.4f}, EulerDynMidSurv={r0['dyn_mid_surv_euler_pct']:5.1f}%):"
        )
        for r in rows:
            part2_flat.append(r)
            print(
                f"    2H={r['window_int_width']:4d} ({r['width_over_ln2']:4.2f}*(ln X)^2) | "
                f"Rough={r['mean_rough_slots']:5.1f} | DynMidSurv={r['mean_dynmid_surv_pct']:4.1f}% (min={r['min_dynmid_surv_pct']:4.1f}%) | "
                f"CleanBP2Redund={r['clean_bp2_redund_pct']:4.1f}% | BP2/Rough={r['mean_bp2_over_rough_pct']:4.1f}% (max={r['max_bp2_over_rough_pct']:4.1f}%) | "
                f"MinPr={r['min_primes_observed']:2d}"
            )

    # ------------------------------------------------------------------
    # PART 3: Coset-Clean Squarorial Second-Timing Trajectories
    # ------------------------------------------------------------------
    sq_specs = SQ_TRAJECTORIES[:-2] if args.self_test else SQ_TRAJECTORIES
    n_sq_steps = 30 if args.self_test else args.sq_steps
    sq_tasks = [
        {"label": lbl, "x0": x0, "n_slots": ns, "stage_s": st, "n_steps": n_sq_steps}
        for lbl, x0, ns, st in sq_specs
    ]

    part3_rows: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_clean_squarorial_trajectory, t) for t in sq_tasks]):
            part3_rows.append(fut.result())
    ord_map = {lbl: i for i, (lbl, _, _, _) in enumerate(sq_specs)}
    part3_rows.sort(key=lambda r: ord_map[str(r["label"])])

    print("\n=== [PART 3] COSET-CLEAN SQUARORIAL SECOND-TIMING TRAJECTORIES (100% ROUGH + PF + p^2 LOCK) ===")
    for r in part3_rows:
        print(
            f"  {r['label']:18s} | Rough={r['locked_rough_slots']:3d} (PF={r['locked_power_free_slots']:2d}) "
            f"| DynMidSurv={r['sq_dynmid_surv_mean_pct']:4.1f}% | CleanBP2Redund={r['sq_clean_bp2_redund_pct']:4.1f}% "
            f"| BP2/Rough={r['sq_bp2_over_rough_mean_pct']:4.1f}% | E2/Rz: {r['t0_e2_over_rz']:.3f} -> {r['sq_e2_over_rz_mean']:.3f} "
            f"| Primes={r['sq_primes_mean']:4.1f} (min={r['sq_primes_min']:2d}, zero={r['sq_zero_prime_steps']})"
        )

    # Save substantive JSON & CSV ledgers
    (args.out_dir / "stage_bisected_record_gaps.json").write_text(json.dumps(part1_rows, indent=2), encoding="utf-8")
    (args.out_dir / "stage_bisected_sliding_sweep.json").write_text(json.dumps(sweep_res, indent=2), encoding="utf-8")
    (args.out_dir / "stage_bisected_squarorial_audit.json").write_text(json.dumps(part3_rows, indent=2), encoding="utf-8")

    for name, rows_data in [
        ("stage_bisected_record_gaps.csv", part1_rows),
        ("stage_bisected_sliding_sweep.csv", part2_flat),
        ("stage_bisected_squarorial_audit.csv", part3_rows),
    ]:
        with (args.out_dir / name).open("w", newline="", encoding="utf-8") as fh:
            writer = csv.DictWriter(fh, fieldnames=list(rows_data[0].keys()))
            writer.writeheader()
            writer.writerows(rows_data)

    print(f"\nCOMPLETE in {round(time.perf_counter() - t0, 2)}s -> Saved stage_bisected_* JSON/CSV logs to {args.out_dir}/")


if __name__ == "__main__":
    main()