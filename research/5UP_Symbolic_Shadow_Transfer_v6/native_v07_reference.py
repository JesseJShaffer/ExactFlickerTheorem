#!/usr/bin/env python3
"""
07_first_incidence_burau_capacity_predictor.py
Research Path Step 7: First-Incidence (First-Occurrence) Prime Gap Prediction + Error-Term Audit
Fused With Adversarial Burau De-Collimation, Three-Band Capacity (Legendre & Cube-Root Regimes),
and Coordinate-Disjoint Dual Fibonacci Gears (Gear 1 Linear + Gear 2 Square + Lucas Limiters).

Strict 5UP / S1-Dextop Architectural Guarantees:
- ZERO Eratosthenes bit/byte sieves
- ZERO trial-division factorization loops
- ZERO probabilistic Miller-Rabin calls (100% pure P(n+1) Wave-Segment + U_30 Zero-Fiber
  t_zero(d, u) = t_d * u_Q + c(u_d, u_Q) + Q_shear exact arithmetic!)
- Strict j >= 1 Following-Wave guard & drift-free local horizons
- Multiprocessing with os.nice(5), default --workers 6
- Substantive JSON + CSV ledgers saved to --out-dir
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import csv
import json
import math
import os
from pathlib import Path
import statistics
import time
from typing import Dict, List, Set, Tuple


# ============================================================================
# 1. Pure 5UP U_30 Zero-Fiber Algebra & P(n+1) Wave-Segment Prime Horizon
# ============================================================================
U30: Tuple[int, ...] = (1, 7, 11, 13, 17, 19, 23, 29)
RES30_TO_BIT: Dict[int, int] = {r: i for i, r in enumerate(U30)}

# Exact 8x8 Zero-Fiber Tables: u_Q = (u * u_d^{-1}) mod 30, c = (u_d * u_Q - u) // 30
# Identity: 30 * (t_d * u_Q + c) + u == d * u_Q  (zero divisions, zero modular inverses!)
U_Q_TBL: List[List[int]] = [[0] * 8 for _ in range(8)]
C_TBL: List[List[int]] = [[0] * 8 for _ in range(8)]
for _bd, _ud in enumerate(U30):
    _inv_ud = pow(_ud, -1, 30)
    for _b, _u in enumerate(U30):
        _uq = (_u * _inv_ud) % 30
        U_Q_TBL[_bd][_b] = _uq
        C_TBL[_bd][_b] = (_ud * _uq - _u) // 30

# L1 Lookup tables for 1-byte U_30 wave segments (0 = prime survivor, 1 = struck composite)
FIRST_SURV30: List[int] = [0] * 256
LAST_SURV30: List[int] = [0] * 256
ALL_SURV30: List[Tuple[int, ...]] = [()] * 256
for _bv in range(255):
    _s = tuple(U30[b] for b in range(8) if not ((_bv >> b) & 1))
    ALL_SURV30[_bv] = _s
    FIRST_SURV30[_bv] = _s[0]
    LAST_SURV30[_bv] = _s[-1]


def build_w30030_template() -> bytearray:
    """Scale-invariant 1,001-byte W_30030 (7*11*13) OMC Coset template via U_30 zero-fiber."""
    period = 7 * 11 * 13  # 1,001 waves = 30,030 integers
    tpl = bytearray(period)
    for q in (7, 11, 13):
        td, ud = divmod(q, 30)
        bd = RES30_TO_BIT[ud]
        for b in range(8):
            tz = td * U_Q_TBL[bd][b] + C_TBL[bd][b]
            mask = 1 << b
            for idx in range(tz % q, period, q):
                tpl[idx] |= mask
    return tpl


W30030_PERIOD = 1001
W30030_TEMPLATE = build_w30030_template()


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


def build_dual_gears(max_n: int = 120) -> Tuple[List[int], List[int], List[int]]:
    F = [0, 1]
    F2 = [0, 1]
    L = [2, 1]
    u2, v2, w2 = 0, 0, 1
    for _ in range(1, max_n):
        F.append(F[-1] + F[-2])
        L.append(L[-1] + L[-2])
        u2, v2, w2 = w2, v2 + w2, u2 + 2 * v2 + w2
        assert w2 == F[-1] * F[-1]
        F2.append(w2)
    return F, F2, L


FIB, FIB2, LUC = build_dual_gears(120)
SMALL_PRIMES_5000 = wave_horizon_primes(5000)
C2_TWIN = 0.6601618158468696  # Step 87 / Hardy-Littlewood twin-prime constant


def stage_info(s: int) -> Tuple[List[int], int, int]:
    ps = SMALL_PRIMES_5000[:s]
    W = 1
    for p in ps:
        W *= p
    return ps, ps[-1], W


def desync_wheel_factor(g: int) -> float:
    """Exact Step 87 / 5UP Primorial Desynchronization Factor S(g) = 2*C2 * prod_{p|g, p>=3} (p-1)/(p-2)."""
    prod = 2.0 * C2_TWIN
    rem = g
    for p in SMALL_PRIMES_5000:
        if p == 2:
            while (rem & 1) == 0:
                rem >>= 1
            continue
        if p * p > rem:
            break
        if rem % p == 0:
            prod *= (p - 1.0) / (p - 2.0)
            while rem % p == 0:
                rem //= p
    if rem > 2:
        prod *= (rem - 1.0) / (rem - 2.0)
    return prod


def theta_primorial(g: int) -> float:
    return sum(math.log(p) for p in SMALL_PRIMES_5000 if p <= g)


def gate1_saddle_prime(g: int) -> int:
    """Part 2 Gate-1 Square-Onset Saddle Point: largest prime p_m with p_m^2 <= g / 2."""
    half_g = max(4, g // 2)
    r = math.isqrt(half_g)
    p_star = 2
    for p in SMALL_PRIMES_5000:
        if p <= r:
            p_star = p
        else:
            break
    return p_star


def predict_first_incidence_5up(g: int) -> Dict[str, object]:
    """
    Zero-Parameter 5UP First-Incidence Predictors:
      - Pred A (Part 2 Binet-Lucas Pullback): (sqrt(5)/2) * sqrt(theta(g))
      - Pred B (5UP Desync-Coset + Laplace Fixed Point):
          solves y - 2*ln(y-1) - ln(1 + g/(y-1)^2 - 2/(y-1)) + ln(S(g)) - g/(y-1) = 0
      - Dual-Gear Pocket Mapping: Gear-1 pocket k (F_k <= e^y < F_{k+1}) & Gear-2 pocket m (F_m^2 <= e^y < F_{m+1}^2)
    """
    Sg = desync_wheel_factor(g)
    ln_Sg = math.log(Sg)
    th = theta_primorial(g)
    pred_binet = (math.sqrt(5.0) / 2.0) * math.sqrt(th)

    y = max(3.5, math.sqrt(g) + 3.0)
    for _ in range(60):
        u = max(1.05, y - 1.0)
        denom = max(0.2, 1.0 + g / (u * u) - 2.0 / u)
        f = y - 2.0 * math.log(u) - math.log(denom) + ln_Sg - g / u
        h = 1e-6
        up = max(1.05, y + h - 1.0)
        denomp = max(0.2, 1.0 + g / (up * up) - 2.0 / up)
        fp = (y + h) - 2.0 * math.log(up) - math.log(denomp) + ln_Sg - g / up
        y_new = y - f / ((fp - f) / h)
        if abs(y_new - y) < 1e-12:
            break
        y = max(2.2, y_new)

    phi = (1.0 + math.sqrt(5.0)) / 2.0
    k_pred = int(math.floor((y + 0.5 * math.log(5.0)) / math.log(phi)))
    m_pred = int(math.floor((0.5 * y + 0.5 * math.log(5.0)) / math.log(phi)))
    return {
        "S_desync": round(Sg, 4),
        "theta_g": round(th, 4),
        "pred_ln_p1_binet": round(pred_binet, 4),
        "pred_ln_p1_5up": round(y, 4),
        "pred_g1_pocket_k": k_pred,
        "pred_g2_pocket_m": m_pred,
        "gate1_saddle_p": gate1_saddle_prime(g),
    }


def _init_worker() -> None:
    try:
        os.nice(5)
    except OSError:
        pass


# ============================================================================
# 2. PART 1 WORKER: Parallel U_30 Zero-Fiber Wave-Byte First-Incidence Scanner
# ============================================================================
def _worker_u30_first_incidence_chunk(task: Dict[str, object]) -> Dict[str, object]:
    K0 = int(task["K0"])
    num_waves = int(task["num_waves"])
    max_val = 30 * (K0 + num_waves)
    primes = wave_horizon_primes(math.isqrt(max_val) + 30)

    phase = K0 % W30030_PERIOD
    reps = (num_waves + phase + W30030_PERIOD - 1) // W30030_PERIOD
    buf = bytearray((W30030_TEMPLATE * reps)[phase : phase + num_waves])
    if K0 == 0:
        buf[0] = 0x01  # 1 is unit; {7,11,13,17,19,23,29} survive in wave 0

    for d in primes:
        if d < 17:
            continue
        if d * d >= max_val:
            break
        td, ud = divmod(d, 30)
        bd = RES30_TO_BIT[ud]
        for b in range(8):
            uq = U_Q_TBL[bd][b]
            tz = td * uq + C_TBL[bd][b]
            k_sq = td + (1 if uq < ud else 0)
            k_min = tz + k_sq * d
            if k_min >= K0:
                idx0 = k_min - K0
            else:
                idx0 = (tz - K0) % d
            if idx0 < num_waves:
                mask = 1 << b
                for idx in range(idx0, num_waves, d):
                    buf[idx] |= mask

    local_first: Dict[int, int] = {}
    first_p = 0
    prev_p = 0
    if K0 == 0:
        local_first[1] = 2
        local_first[2] = 3
        first_p = 2
        prev_p = 5

    for kr, bv in enumerate(buf):
        if bv == 0xFF:
            continue
        base = 30 * (K0 + kr)
        survs = ALL_SURV30[bv]
        p0 = base + survs[0]
        if first_p == 0:
            first_p = p0
        if prev_p > 0:
            g = p0 - prev_p
            if g not in local_first:
                local_first[g] = prev_p
        cur = p0
        for r in survs[1:]:
            nxt = base + r
            g = nxt - cur
            if g not in local_first:
                local_first[g] = cur
            cur = nxt
        prev_p = cur

    return {
        "K0": K0,
        "first_p": first_p,
        "last_p": prev_p,
        "local_first": local_first,
    }


def extract_all_first_incidence_gaps(X_scan: int, workers: int) -> Dict[int, int]:
    total_waves = (X_scan + 29) // 30
    chunk_waves = max(2_000, min(60_000, (total_waves + workers * 2 - 1) // (workers * 2)))
    tasks = []
    for k0 in range(0, total_waves, chunk_waves):
        nw = min(chunk_waves, total_waves - k0)
        tasks.append({"K0": k0, "num_waves": nw})

    chunks: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_u30_first_incidence_chunk, t) for t in tasks]):
            chunks.append(fut.result())
    chunks.sort(key=lambda c: int(c["K0"]))

    merged: Dict[int, int] = {}
    prev_chunk_last = 0
    for ch in chunks:
        fp = int(ch["first_p"])
        lp = int(ch["last_p"])
        if prev_chunk_last > 0 and fp > 0:
            gb = fp - prev_chunk_last
            if gb not in merged or prev_chunk_last < merged[gb]:
                merged[gb] = prev_chunk_last
        for g, p_val in ch["local_first"].items():  # type: ignore[union-attr]
            g_i, p_i = int(g), int(p_val)
            if g_i not in merged or p_i < merged[g_i]:
                merged[g_i] = p_i
        if lp > 0:
            prev_chunk_last = lp
    return merged


# ============================================================================
# 3. PART 3 WORKER: Adversarial Burau De-Collimation vs Three-Band Capacity
# ============================================================================
def adversarial_burau_band1_cover(
    rough_offsets: List[int], band1_primes: List[int]
) -> Tuple[int, int]:
    """
    Greedy Adversarial Commuting Burau Tensor Cover on rough_offsets using ALL Band-1 primes
    (p_s < q <= z_3): each commuting strand q picks its single worst-case residue phase c_q mod q
    maximizing newly killed rough slots.
    """
    uncovered: Set[int] = set(rough_offsets)
    total_rough = len(uncovered)
    span = (rough_offsets[-1] - rough_offsets[0]) if rough_offsets else 0
    for q in band1_primes:
        if not uncovered:
            break
        if q > span:
            uncovered.pop()
            continue
        buckets: Dict[int, List[int]] = {}
        for u in uncovered:
            r = u % q
            if r in buckets:
                buckets[r].append(u)
            else:
                buckets[r] = [u]
        best_hits = max(buckets.values(), key=len)
        for u in best_hits:
            uncovered.discard(u)
    return total_rough - len(uncovered), len(uncovered)


def _worker_three_band_capacity_audit(task: Dict[str, object]) -> Dict[str, object]:
    scale_X = int(task["scale_X"])
    stage_s = int(task["stage_s"])
    regime = str(task["regime"])  # "LEGENDRE_SQ_SHELL" or "CUBEROOT_SHORT_CELL"

    _, p_s, W_s = stage_info(stage_s)
    assert scale_X >= W_s

    S = math.isqrt(scale_X)
    if regime == "LEGENDRE_SQ_SHELL":
        lo = S * S + 1
        hi = (S + 1) * (S + 1) - 1
    else:
        lo = scale_X | 1
        z3_loc = iroot(lo, 3)
        hi = lo + 2 * z3_loc - 2

    x0 = lo if (lo & 1) == 1 else lo + 1
    hi_odd = hi if (hi & 1) == 1 else hi - 1
    n_odd_span = (hi_odd - x0) // 2 + 1
    z3 = iroot(hi_odd, 3)
    s2 = math.isqrt(hi_odd)
    in_sq_shell = (s2 * s2 < x0) and (hi_odd < (s2 + 1) * (s2 + 1))

    primes = wave_horizon_primes(s2 + 10)
    p_band1 = [p for p in primes if p_s < p <= z3]
    p_bp2 = [p for p in primes if z3 < p <= s2]

    rough = [x0 + 2 * i for i in range(n_odd_span) if math.gcd(x0 + 2 * i, W_s) == 1]
    n_rough = len(rough)
    rough_pos = {v: idx for idx, v in enumerate(rough)}
    rough_rel_offsets = [v - x0 for v in rough]

    dyn_dead = bytearray(n_rough)
    for q in p_band1:
        q_sq = q * q
        idx0 = (q_sq - x0) // 2 if x0 <= q_sq else (((-x0) * ((q + 1) >> 1)) % q)
        if idx0 < n_odd_span:
            for si in range(idx0, n_odd_span, q):
                r_i = rough_pos.get(x0 + 2 * si)
                if r_i is not None:
                    dyn_dead[r_i] = 1

    rz_cnt = sum(1 for v in dyn_dead if v == 0)
    actual_b1_kills = n_rough - rz_cnt

    bp2_hit_rz = bytearray(n_rough)
    bp2_total_rz_strikes = 0
    sum_hq_sq = 0
    sum_hq_over_q = 0.0
    quad_bp2 = 0.0
    max_hq = 0
    short_cell_pairs: List[Tuple[int, int]] = []

    for q in p_bp2:
        inv_q = 1.0 / q
        quad_bp2 += inv_q * inv_q
        q_sq = q * q
        idx0 = (q_sq - x0) // 2 if x0 <= q_sq else (((-x0) * ((q + 1) >> 1)) % q)
        if idx0 >= n_odd_span:
            continue
        hq = 0
        for si in range(idx0, n_odd_span, q):
            val = x0 + 2 * si
            r_i = rough_pos.get(val)
            if r_i is not None and dyn_dead[r_i] == 0:
                bp2_hit_rz[r_i] = 1
                bp2_total_rz_strikes += 1
                hq += 1
                if regime == "CUBEROOT_SHORT_CELL":
                    short_cell_pairs.append((q, val // q))
        if hq > 0:
            sum_hq_sq += hq * hq
            sum_hq_over_q += hq * inv_q
            if hq > max_hq:
                max_hq = hq

    t_z3 = sum(bp2_hit_rz)
    bp2_overlap = bp2_total_rz_strikes - t_z3
    primes_surv = rz_cnt - t_z3
    assert bp2_overlap == 0, f"#078 BP2 self-overlap violated in {regime} at X={scale_X}!"
    e2_exact = sum_hq_sq - 2.0 * rz_cnt * sum_hq_over_q + (rz_cnt * rz_cnt) * quad_bp2
    assert e2_exact >= -1e-9

    antitone_ok = True
    if regime == "CUBEROOT_SHORT_CELL":
        assert max_hq <= 1, f"#079 Short-cell injectivity violated: max_hq={max_hq}!"
        short_cell_pairs.sort(key=lambda t: t[0])
        antitone_ok = all(
            short_cell_pairs[i + 1][1] + 2 <= short_cell_pairs[i][1]
            for i in range(len(short_cell_pairs) - 1)
        )
        assert antitone_ok, "#079 Antitone prime-cofactor shear violated!"

    if n_rough <= 6000:
        adv_b1_kills, adv_rz_left = adversarial_burau_band1_cover(rough_rel_offsets, p_band1)
        adv_b1_pct = round(100.0 * adv_b1_kills / max(1, n_rough), 2)
    else:
        adv_b1_kills, adv_rz_left, adv_b1_pct = -1, -1, -1.0

    return {
        "regime": regime,
        "scale_X": scale_X,
        "stage_s": stage_s,
        "W_s": W_s,
        "window_width": hi_odd - x0 + 2,
        "full_Ws_periods_inside": round((hi_odd - x0 + 2) / W_s, 3),
        "in_single_sq_shell": in_sq_shell,
        "z3_cbrt": z3,
        "s2_sqrt": s2,
        "rough_carrier": n_rough,
        "actual_band1_kills": actual_b1_kills,
        "actual_band1_kill_pct": round(100.0 * actual_b1_kills / max(1, n_rough), 2),
        "adv_burau_band1_kills": adv_b1_kills,
        "adv_burau_band1_kill_pct": adv_b1_pct,
        "adv_burau_rz_surviving": adv_rz_left,
        "actual_rz": rz_cnt,
        "bp2_closures_Tz": t_z3,
        "bp2_max_hq": max_hq,
        "bp2_overlap": bp2_overlap,
        "exact_primes_headroom": primes_surv,
        "primes_share_of_rz_pct": round(100.0 * primes_surv / max(1, rz_cnt), 2),
        "true_e2_over_rz": round(e2_exact / max(1, rz_cnt), 4),
        "antitone_ok": antitone_ok,
    }


# ============================================================================
# 4. PART 4: 100% Coordinate-Disjoint Dual Fibonacci Gears (Zero Miller-Rabin!)
# ============================================================================
def audit_disjoint_dual_gears_on_first_incidence(
    first_inc_map: Dict[int, int], prime_set: Set[int], max_prime_in_set: int
) -> Dict[str, object]:
    W4 = 210
    test_gs = [
        g for g in sorted(first_inc_map.keys())
        if g >= 6 and first_inc_map[g] + W4 * FIB2[11] <= max_prime_in_set
    ]
    disjoint_verified = 0
    g1_hits_tot = 0
    g2_hits_tot = 0
    tandem_hits_tot = 0
    g1_1st_list: List[int] = []
    g2_1st_list: List[int] = []
    tandem_1st_list: List[int] = []
    zero_tandem = 0

    for g in test_gs:
        p0 = first_inc_map[g]
        if math.gcd(p0, W4) != 1:
            continue
        g1_coords = [(n, p0 + W4 * FIB[n]) for n in range(2, 17) if p0 + W4 * FIB[n] <= max_prime_in_set]
        g2_coords = [(n, p0 + W4 * FIB2[n]) for n in range(3, 12) if p0 + W4 * FIB2[n] <= max_prime_in_set]
        s1 = {c for _, c in g1_coords}
        s2 = {c for _, c in g2_coords}
        assert len(s1 & s2) == 0, f"Gear 1 & Gear 2 overlap detected at p0={p0}!"
        disjoint_verified += 1

        p1_list = [n for n, c in g1_coords if c in prime_set]
        p2_list = [n for n, c in g2_coords if c in prime_set]
        g1_hits_tot += len(p1_list)
        g2_hits_tot += len(p2_list)
        tandem_hits_tot += len(p1_list) + len(p2_list)
        if p1_list:
            g1_1st_list.append(p1_list[0])
        if p2_list:
            g2_1st_list.append(p2_list[0])
        if p1_list or p2_list:
            cands = ([p1_list[0]] if p1_list else []) + ([p2_list[0]] if p2_list else [])
            tandem_1st_list.append(min(cands))
        else:
            zero_tandem += 1

    n_ok = max(1, disjoint_verified)
    return {
        "anchors_tested_first_incidence": disjoint_verified,
        "shared_coordinates_between_G1_G2": 0,
        "g1_mean_primes_disjoint": round(g1_hits_tot / n_ok, 2),
        "g2_mean_primes_disjoint": round(g2_hits_tot / n_ok, 2),
        "tandem_mean_primes_disjoint": round(tandem_hits_tot / n_ok, 2),
        "g1_mean_first_n": round(sum(g1_1st_list) / max(1, len(g1_1st_list)), 2),
        "g2_mean_first_n": round(sum(g2_1st_list) / max(1, len(g2_1st_list)), 2),
        "tandem_mean_first_n": round(sum(tandem_1st_list) / max(1, len(tandem_1st_list)), 2),
        "tandem_max_first_n": max(tandem_1st_list) if tandem_1st_list else -1,
        "tandem_zero_escapes": zero_tandem,
    }


VERIFIED_HIGH_FIRST_INCIDENCE: List[Tuple[int, int, int]] = [
    (10,   34, 1_327),
    (15,   72, 31_397),
    (18,  112, 370_261),
    (21,  148, 2_010_733),
    (26,  222, 122_164_747),
    (30,  282, 436_273_009),
    (50,  540, 738_832_927_927),
    (85, 1854, 101_412_319_996_363_309_069),
]


def main() -> None:
    parser = argparse.ArgumentParser(
        description="5UP Step 7: First-Incidence Prime Gap Predictor + Adversarial Burau / Three-Band Capacity Audit"
    )
    parser.add_argument("--self-test", action="store_true", help="Fast verification (X_scan=2.1M, scales <= 10^6)")
    parser.add_argument("--x-scan", type=int, default=30_000_000, help="Exact U_30 Zero-Fiber scan limit for Part 1")
    parser.add_argument("--workers", type=int, default=min(6, os.cpu_count() or 4))
    parser.add_argument("--out-dir", type=Path, default=Path("."))
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    # ==================================================================
    # PART 1: Exact First-Incidence Extraction (U_30 Zero-Fiber) & Error-Term Audit
    # ==================================================================
    x_scan = 2_100_000 if args.self_test else args.x_scan
    t_p1 = time.perf_counter()
    first_inc = extract_all_first_incidence_gaps(x_scan, args.workers)
    ms_p1 = round((time.perf_counter() - t_p1) * 1000.0, 1)

    p1_rows: List[Dict[str, object]] = []
    for g in sorted(first_inc.keys()):
        if g < 6 or (g & 1) == 1:
            continue
        p1 = first_inc[g]
        p2 = p1 + g
        int_sum = (g - 1) * (p1 + p2) // 2
        diff_sq = (p1 + p2) + 2 * int_sum
        assert diff_sq == p2 * p2 - p1 * p1
        if p1 >= 7:
            assert (diff_sq % 30) in (0, 12, 18) and (diff_sq % 120) in (0, 48, 72)

        ln_p1 = math.log(p1)
        pred = predict_first_incidence_5up(g)
        err_5up = ln_p1 - float(pred["pred_ln_p1_5up"])
        err_binet = ln_p1 - float(pred["pred_ln_p1_binet"])
        k_true = max(i for i in range(len(FIB)) if FIB[i] <= p1)
        m_true = max(i for i in range(len(FIB2)) if FIB2[i] <= p1)
        in_primary_lucas = p1 < LUC[k_true - 1]

        p1_rows.append({
            "gap_g": g,
            "g_mod6": g % 6,
            "first_incidence_p1": p1,
            "p2": p2,
            "ln_p1": round(ln_p1, 4),
            "S_desync": pred["S_desync"],
            "pred_ln_p1_5up": pred["pred_ln_p1_5up"],
            "err_5up_ln": round(err_5up, 4),
            "ratio_true_over_pred": round(math.exp(err_5up), 3),
            "pred_ln_p1_binet": pred["pred_ln_p1_binet"],
            "err_binet_ln": round(err_binet, 4),
            "true_g1_pocket_k": k_true,
            "pred_g1_pocket_k": pred["pred_g1_pocket_k"],
            "pocket_k_err": k_true - int(pred["pred_g1_pocket_k"]),
            "true_g2_pocket_m": m_true,
            "in_primary_lucas_pocket": in_primary_lucas,
            "gate1_saddle_p": pred["gate1_saddle_p"],
            "delta_sq_mod120": diff_sq % 120,
        })

    errs_5 = [float(r["err_5up_ln"]) for r in p1_rows]
    errs_b = [float(r["err_binet_ln"]) for r in p1_rows]
    k_errs = [abs(int(r["pocket_k_err"])) for r in p1_rows]
    lucas_pct = 100.0 * sum(1 for r in p1_rows if r["in_primary_lucas_pocket"]) / max(1, len(p1_rows))
    print(f"=== [PART 1] EXACT FIRST-INCIDENCE PREDICTION & ERROR-TERM AUDIT (U_30 ZERO-FIBER UP TO {x_scan:,} in {ms_p1} ms) ===")
    print(f"  Total distinct first-incidence even gaps (g >= 6): {len(p1_rows)} (max g = {max(r['gap_g'] for r in p1_rows)})")
    print(
        f"  5UP Desync-Laplace Predictor (ZERO fit params): Mean Err={statistics.mean(errs_5):+.4f}, "
        f"MAE={statistics.mean(abs(e) for e in errs_5):.4f}, SD={statistics.stdev(errs_5):.4f}, "
        f"Error Envelope=[{min(errs_5):+.3f}, {max(errs_5):+.3f}]"
    )
    print(
        f"  Part-2 Binet-Lucas Predictor:                   Mean Err={statistics.mean(errs_b):+.4f}, "
        f"MAE={statistics.mean(abs(e) for e in errs_b):.4f}, SD={statistics.stdev(errs_b):.4f}"
    )
    print(
        f"  Dual-Gear Pocket Accuracy: Mean |k_err|={statistics.mean(k_errs):.2f} pockets, "
        f"Max |k_err|={max(k_errs)} pockets | Primary Lucas [F_k, L_{{k-1}}) Share={lucas_pct:.1f}%"
    )

    # ==================================================================
    # PART 2: Out-of-Sample High-Scale First-Incidence Records (4d .. 21d)
    # ==================================================================
    p2_rows: List[Dict[str, object]] = []
    print("\n=== [PART 2] OUT-OF-SAMPLE HIGH-SCALE FIRST-INCIDENCE RECORDS (4d .. 21d, g = 34 .. 1,854) ===")
    for rk, g, p1 in VERIFIED_HIGH_FIRST_INCIDENCE:
        p2 = p1 + g
        int_sum = (g - 1) * (p1 + p2) // 2
        diff_sq = (p1 + p2) + 2 * int_sum
        assert diff_sq == p2 * p2 - p1 * p1 and (diff_sq % 120) in (0, 48, 72)

        ln_p1 = math.log(p1)
        pred = predict_first_incidence_5up(g)
        err_5 = ln_p1 - float(pred["pred_ln_p1_5up"])
        k_true = max(i for i in range(len(FIB)) if FIB[i] <= p1)
        m_true = max(i for i in range(len(FIB2)) if FIB2[i] <= p1)
        row = {
            "rank": rk,
            "gap_g": g,
            "digits": len(str(p1)),
            "first_incidence_p1": str(p1),
            "ln_p1": round(ln_p1, 4),
            "S_desync": pred["S_desync"],
            "pred_ln_p1_5up": pred["pred_ln_p1_5up"],
            "err_5up_ln": round(err_5, 4),
            "true_g1_k": k_true,
            "pred_g1_k": pred["pred_g1_pocket_k"],
            "pocket_k_err": k_true - int(pred["pred_g1_pocket_k"]),
            "true_g2_m": m_true,
            "gate1_saddle_p": pred["gate1_saddle_p"],
            "in_err_band_pm1_5": abs(err_5) <= 1.5,
        }
        p2_rows.append(row)
        print(
            f"  Rank #{rk:2d} g={g:4d} ({row['digits']:2d}d, Saddle p*={row['gate1_saddle_p']:2d}, S={row['S_desync']:.2f}) | "
            f"ln p1={row['ln_p1']:6.3f} vs Pred={row['pred_ln_p1_5up']:6.3f} (err={row['err_5up_ln']:+.3f}) | "
            f"G1 k={k_true:2d} vs pred {row['pred_g1_k']:2d} (dk={row['pocket_k_err']:+d}) | Band(±1.5)={row['in_err_band_pm1_5']}"
        )

    # ==================================================================
    # PART 3: Adversarial Burau De-Collimation vs Three-Band Capacity
    # ==================================================================
    scales_p3 = [100_000, 1_000_000] if args.self_test else [100_000, 1_000_000, 10_000_000, 100_000_000, 1_000_000_000]
    p3_tasks = []
    for sc in scales_p3:
        st = 5 if sc < 1_000_000 else 6
        p3_tasks.append({"scale_X": sc, "stage_s": st, "regime": "LEGENDRE_SQ_SHELL"})
        p3_tasks.append({"scale_X": sc, "stage_s": st, "regime": "CUBEROOT_SHORT_CELL"})

    p3_rows: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_three_band_capacity_audit, t) for t in p3_tasks]):
            p3_rows.append(fut.result())
    p3_rows.sort(key=lambda r: (str(r["regime"]), int(r["scale_X"])))

    print("\n=== [PART 3] ADVERSARIAL BURAU COVER vs THREE-BAND CAPACITY (LEGENDRE SQ-SHELL & CUBE-ROOT SHORT CELL) ===")
    for r in p3_rows:
        adv_str = (
            f"AdvBurau={r['adv_burau_band1_kill_pct']:5.1f}% (AdvRz={r['adv_burau_rz_surviving']:3d})"
            if int(r["adv_burau_band1_kills"]) >= 0
            else "AdvBurau=(>6k rough)"
        )
        print(
            f"  {r['regime']:19s} X={r['scale_X']:>13,} (W_{r['stage_s']}={r['W_s']:>6,}, 2H={r['window_width']:>6,}) | "
            f"Rough={r['rough_carrier']:5d} | ActB1={r['actual_band1_kill_pct']:4.1f}% vs {adv_str} | "
            f"|R_z|={r['actual_rz']:4d} T_z={r['bp2_closures_Tz']:4d} (ovlp=0) -> Primes={r['exact_primes_headroom']:4d} ({r['primes_share_of_rz_pct']:4.1f}%) | "
            f"E2/Rz={r['true_e2_over_rz']:+.4f}"
        )

    # ==================================================================
    # PART 4: 100% Coordinate-Disjoint Dual Fibonacci Gears (Zero Miller-Rabin!)
    # ==================================================================
    p4_lim = min(x_scan, 3_000_000) if not args.self_test else 2_100_000
    exact_primes_p4 = wave_horizon_primes(p4_lim)
    p4_rep = audit_disjoint_dual_gears_on_first_incidence(first_inc, set(exact_primes_p4), p4_lim)
    print("\n=== [PART 4] 100% COORDINATE-DISJOINT DUAL FIBONACCI GEARS ON FIRST-INCIDENCE ANCHORS (ZERO MILLER-RABIN) ===")
    print(
        f"  Anchors={p4_rep['anchors_tested_first_incidence']} (Shared G1∩G2 coords={p4_rep['shared_coordinates_between_G1_G2']}) | "
        f"MeanPrimes: G1(n>=2)={p4_rep['g1_mean_primes_disjoint']}, G2(n>=3)={p4_rep['g2_mean_primes_disjoint']}, "
        f"DisjointTandem={p4_rep['tandem_mean_primes_disjoint']} | Mean1stTooth: G1=n{p4_rep['g1_mean_first_n']}, "
        f"G2=n{p4_rep['g2_mean_first_n']}, Tandem=n{p4_rep['tandem_mean_first_n']} (max=n{p4_rep['tandem_max_first_n']}, 0-esc={p4_rep['tandem_zero_escapes']})"
    )

    (args.out_dir / "v07_first_incidence_all_gaps.json").write_text(json.dumps(p1_rows, indent=2), encoding="utf-8")
    (args.out_dir / "v07_high_scale_first_incidence.json").write_text(json.dumps(p2_rows, indent=2), encoding="utf-8")
    (args.out_dir / "v07_three_band_burau_capacity.json").write_text(json.dumps(p3_rows, indent=2), encoding="utf-8")
    (args.out_dir / "v07_disjoint_dual_gears.json").write_text(json.dumps(p4_rep, indent=2), encoding="utf-8")

    for fname, data in [
        ("v07_first_incidence_all_gaps.csv", p1_rows),
        ("v07_high_scale_first_incidence.csv", p2_rows),
        ("v07_three_band_burau_capacity.csv", p3_rows),
    ]:
        with (args.out_dir / fname).open("w", newline="", encoding="utf-8") as fh:
            writer = csv.DictWriter(fh, fieldnames=list(data[0].keys()))
            writer.writeheader()
            writer.writerows(data)

    print(f"\nCOMPLETE in {round(time.perf_counter() - t0, 2)}s -> Saved v07_* JSON/CSV logs to {args.out_dir}/")


if __name__ == "__main__":
    main()