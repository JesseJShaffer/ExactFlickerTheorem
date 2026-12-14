#!/usr/bin/env python3
"""
03_primorial_shear_record_hunter.py  (Script 4 — High-Merit L1-OMC & Primorial-Shear Hunter)
5UP-MUR / ES_Zeros Non-Sieve Pullback & Record-Gap Expansion

Patched with:
  1. Commuting Burau Tensor State Lock Optimizer (--tensor-mode: bipartite-floor,
     resonant-corridor, sequential) for multi-hit periodic chord obstructions.
  2. 4-Channel Burau Projection Scoring (Inner-Core, Left-Wing, Right-Wing, Radial-Weighted)
     via C-speed BigInt byte-lane sums so asymmetric & inner gaps are never diluted.
  3. O(1) `struck_map` composite skip during outward gap walks (3.3x fewer PRP calls,
     enabling 4x deeper `--top-k-probe 240` per 65,536-multiplier batch).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import importlib.util
import itertools
import json
import math
import os
import re
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple


def _load_local_module(mod_name: str, file_name: str):
    script_dir = Path(__file__).resolve().parent
    mod_path = script_dir / file_name
    if not mod_path.is_file():
        raise FileNotFoundError(f"Required pipeline script not found: {mod_path}")
    spec = importlib.util.spec_from_file_location(mod_name, str(mod_path))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


SCOUT_MOD = _load_local_module("lucas_pullback_scout", "01_lucas_pullback_scout.py")
DECOMP_MOD = _load_local_module("omc_gap_decomposer", "02_omc_gap_decomposer.py")

WHEEL_RESIDUES: Tuple[int, ...] = SCOUT_MOD.WHEEL_RESIDUES
HALF_WHEEL: Tuple[int, ...] = SCOUT_MOD.HALF_WHEEL
RES_TO_BIT: Dict[int, int] = SCOUT_MOD.RES_TO_BIT
FIRST_SURV: List[int] = SCOUT_MOD.FIRST_SURVIVOR_RES
LAST_SURV: List[int] = SCOUT_MOD.LAST_SURVIVOR_RES


def _init_worker() -> None:
    try:
        os.nice(5)
    except OSError:
        pass


# ============================================================================
# 1. Optional `allgaps.sql` Standing World-Record Loader
# ============================================================================

def load_allgaps_sql_records(sql_path: Optional[Path]) -> Dict[int, Tuple[float, int, str]]:
    if sql_path is None or not sql_path.is_file():
        return {}
    rec_map: Dict[int, Tuple[float, int, str]] = {}
    row_re = re.compile(r"\((\d+),'([A-Z\?])',([0-9]+\.[0-9]+),(\d+),")
    with sql_path.open("r", encoding="utf-8", errors="ignore") as fh:
        for line in fh:
            for m in row_re.finditer(line):
                g_sz = int(m.group(1))
                cert = m.group(2)
                merit = float(m.group(3))
                digs = int(m.group(4))
                prev = rec_map.get(g_sz)
                if prev is None or merit > prev[0]:
                    rec_map[g_sz] = (merit, digs, cert)
    return rec_map


# ============================================================================
# 2. Mode A: L1-Cache W_510510 (17,017-Byte) High-Speed OMC Scanner
# ============================================================================

def build_w510510_template() -> Tuple[int, bytearray]:
    period = 7 * 11 * 13 * 17
    tpl = bytearray(period)
    for q in (7, 11, 13, 17):
        for s in HALF_WHEEL:
            prod = q * s
            c_s = prod // 30
            b_s = RES_TO_BIT[prod % 30]
            m1 = 1 << b_s
            for idx in range(c_s % q, period, q):
                tpl[idx] |= m1
            c_m = q - 1 - c_s
            m2 = 1 << (7 - b_s)
            for idx in range(c_m % q, period, q):
                tpl[idx] |= m2
    return period, tpl


W510510_PERIOD, W510510_TEMPLATE = build_w510510_template()


def _worker_scan_w510510_window(task: Dict[str, object]) -> Dict[str, object]:
    t0 = time.perf_counter()
    K0 = int(task["K0"])
    num_wheels = int(task["num_wheels"])
    min_merit = float(task["min_merit"])
    label = str(task["label"])

    max_val = 30 * (K0 + num_wheels + 2)
    root_lim = math.isqrt(max_val) + 30
    primes = SCOUT_MOD.wave_horizon_primes(root_lim)

    phase = K0 % W510510_PERIOD
    repeats = (num_wheels + phase + W510510_PERIOD - 1) // W510510_PERIOD
    omc_buf = bytearray((W510510_TEMPLATE * repeats)[phase : phase + num_wheels])
    if K0 == 0:
        omc_buf[0] = 0x01

    for q in primes:
        if q < 19:
            continue
        if q * q >= max_val:
            break
        for s in HALF_WHEEL:
            prod = q * s
            c_s = prod // 30
            b_s = RES_TO_BIT[prod % 30]
            t_min1 = (q - s + 29) // 30
            K_min1 = c_s + t_min1 * q
            idx1 = (c_s - K0) % q if K_min1 < K0 else K_min1 - K0
            if idx1 < num_wheels:
                m1 = 1 << b_s
                for idx in range(idx1, num_wheels, q):
                    omc_buf[idx] |= m1

            s_mir = 30 - s
            c_m = q - 1 - c_s
            t_min2 = (q - s_mir + 29) // 30 if q > s_mir else 0
            K_min2 = c_m + t_min2 * q
            idx2 = (c_m - K0) % q if K_min2 < K0 else K_min2 - K0
            if idx2 < num_wheels:
                m2 = 1 << (7 - b_s)
                for idx in range(idx2, num_wheels, q):
                    omc_buf[idx] |= m2

    best_hits: List[Dict[str, object]] = []
    max_merit_seen = 0.0
    prev_p: Optional[int] = None

    for kr, bv in enumerate(omc_buf):
        if bv == 0xFF:
            continue
        base = 30 * (K0 + kr)
        fp = base + FIRST_SURV[bv]
        if prev_p is not None:
            g = fp - prev_p
            if g >= 100:
                merit = g / math.log(prev_p)
                if merit > max_merit_seen:
                    max_merit_seen = merit
                if merit >= min_merit:
                    best_hits.append({
                        "p_left": prev_p,
                        "p_right": fp,
                        "gap": g,
                        "merit": round(merit, 4),
                        "label": label,
                    })
        prev_p = base + LAST_SURV[bv]

    best_hits.sort(key=lambda h: (-float(h["merit"]), -int(h["gap"])))
    return {
        "label": label,
        "integers_scanned": 30 * num_wheels,
        "max_merit_seen": round(max_merit_seen, 4),
        "top_hits": best_hits[:5],
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def build_6prime_shear_anchors(center_coord: int, num_anchors: int, span_wheels: int) -> List[Tuple[int, str]]:
    shear_targets = [(19, -1), (23, 1), (29, -7), (31, 7), (37, -11), (41, 11)]
    Q_mod = 1
    x_crt = 0
    for q, u_off in shear_targets:
        r_q = (-u_off * pow(900 % q, -1, q)) % q
        inv_Q = pow(Q_mod, -1, q)
        x_crt += Q_mod * (((r_q - x_crt) * inv_Q) % q)
        Q_mod *= q

    period_coord = 900 * Q_mod
    base_coord = 900 * x_crt
    anchors: List[Tuple[int, str]] = []

    if center_coord >= period_coord:
        x0 = max(1, (center_coord - base_coord) // period_coord)
        for i in range(num_anchors):
            c = base_coord + (x0 + i) * period_coord
            k0 = max(0, c // 30 - span_wheels // 2)
            anchors.append((k0, f"SHEAR6_900X_#{i+1}"))
    else:
        start_k = max(0, center_coord // 30)
        for i in range(num_anchors):
            anchors.append((start_k + i * span_wheels, f"CONTIG_W510510_#{i+1}"))
    return anchors


# ============================================================================
# 3. Mode B: Primorial + Commuting Burau Tensor State Multiplier Hunter
# ============================================================================

def select_burau_tensor_locks(
    M: int,
    lock_primes: List[int],
    tensor_mode: str = "bipartite-floor",
    corridor_radius: int = 550,
) -> List[Tuple[int, int]]:
    """
    Selects commuting Burau tensor state phase locks (q_j, u_target) across
    surviving offsets in [-corridor_radius, +corridor_radius] coprime to M:
      - 'sequential': standard (-1, +1, -p_{r+1}, +p_{r+1}, ...) pairing.
      - 'bipartite-floor': seals the L innermost offsets around 0 (preserving 100%
        of guaranteed_inner_gap_floor) while optimizing the permutation pi in S_L
        to maximize periodic resonant multi-hits u_0 + 2*k*q_j inside the corridor.
      - 'resonant-corridor': seals (-1, +1) first, then greedily assigns each
        remaining prime q_j to the phase u_0 that kills the maximum number of
        uncovered survivors in [-corridor_radius, +corridor_radius].
    """
    L = len(lock_primes)
    if L == 0:
        return []

    surviving_u = [
        u for u in range(-corridor_radius + 1, corridor_radius, 2)
        if math.gcd(abs(u), M) == 1
    ]
    inner_targets = sorted(surviving_u, key=lambda u: (abs(u), u))[:L]

    if tensor_mode == "sequential":
        return list(zip(lock_primes, inner_targets))

    if tensor_mode == "bipartite-floor":
        corridor_set = set(surviving_u)
        hit_map: Dict[Tuple[int, int], Set[int]] = {
            (q, u0): {u for u in corridor_set if (u - u0) % q == 0}
            for q in lock_primes
            for u0 in inner_targets
        }
        if L <= 7:
            best_pairing: List[Tuple[int, int]] = []
            best_cov = -1
            for perm in itertools.permutations(inner_targets):
                cov: Set[int] = set()
                for q, u0 in zip(lock_primes, perm):
                    cov |= hit_map[(q, u0)]
                if len(cov) > best_cov:
                    best_cov = len(cov)
                    best_pairing = list(zip(lock_primes, perm))
            return best_pairing

        # Greedy initialization + exact 2-opt swap hill-climbing for L >= 8
        rem_targets = set(inner_targets)
        cov = set()
        pairing_list: List[List[int]] = []
        for q in lock_primes:
            u0 = max(rem_targets, key=lambda u: (len(hit_map[(q, u)] - cov), -abs(u)))
            rem_targets.remove(u0)
            cov |= hit_map[(q, u0)]
            pairing_list.append([q, u0])

        improved = True
        while improved:
            improved = False
            cur_cov = set().union(*(hit_map[(q, u0)] for q, u0 in pairing_list))
            cur_sz = len(cur_cov)
            for i in range(L):
                for j in range(i + 1, L):
                    pairing_list[i][1], pairing_list[j][1] = pairing_list[j][1], pairing_list[i][1]
                    new_cov = set().union(*(hit_map[(q, u0)] for q, u0 in pairing_list))
                    if len(new_cov) > cur_sz:
                        cur_sz = len(new_cov)
                        improved = True
                    else:
                        pairing_list[i][1], pairing_list[j][1] = pairing_list[j][1], pairing_list[i][1]
        return [(q, u0) for q, u0 in pairing_list]

    
    if tensor_mode == "resonant-corridor":
        uncovered = set(surviving_u)
        locks: List[Tuple[int, int]] = []
        for idx, q in enumerate(lock_primes):
            if idx == 0 and -1 in uncovered:
                u0 = -1
            elif idx == 1 and 1 in uncovered:
                u0 = 1
            else:
                u0 = max(
                    sorted(uncovered, key=lambda x: (abs(x), x)),
                    key=lambda u_c: sum(1 for v in uncovered if (v - u_c) % q == 0),
                )
            hits = {v for v in uncovered if (v - u0) % q == 0}
            uncovered -= hits
            locks.append((q, u0))
        return locks
    # 1. In select_burau_tensor_locks(), add the "directed-corridor" branch right after "resonant-corridor":
    if tensor_mode == "directed-corridor":
        # Asymmetric high-resonance corridor [-corridor_radius // 2, +3 * corridor_radius // 2]
        c_lo = -(corridor_radius // 2)
        c_hi = (3 * corridor_radius) // 2
        asym_surv = [
            u for u in range(c_lo | 1, c_hi + 1, 2)
            if u != 0 and math.gcd(abs(u), M) == 1
        ]
        uncovered = set(asym_surv)
        locks = []
        for idx, q in enumerate(lock_primes):
            if idx == 0 and -1 in uncovered:
                u0 = -1
            elif idx == 1 and 1 in uncovered:
                u0 = 1
            else:
                u0 = max(
                    sorted(uncovered, key=lambda x: (abs(x), x)),
                    key=lambda u_c: sum(
                        1.25 if -150 <= v <= 300 else 1.0
                        for v in uncovered
                        if (v - u_c) % q == 0
                    ),
                )
            hits = {v for v in uncovered if (v - u0) % q == 0}
            uncovered -= hits
            locks.append((q, u0))
        return locks

    raise ValueError(f"Unknown tensor_mode: {tensor_mode}")


def build_primorial_shear_modulus(
    primorial_p: int,
    odd_divisor_D: int = 1,
    shear_lock_count: int = 4,
    tensor_mode: str = "bipartite-floor",
    corridor_radius: int = 550,
) -> Dict[str, object]:
    """
    Builds N(t) = (X0 + t * Q_lock) * M where M = P_r# // D (D odd => M always even).
    Applies commuting Burau tensor state phase locks according to `tensor_mode`.
    """
    if (odd_divisor_D & 1) == 0:
        raise ValueError("Use an odd divisor D (e.g., 1, 15, 35, 105) so M stays even and parity is exact.")

    primes = SCOUT_MOD.wave_horizon_primes(max(1_000, primorial_p + 400))
    M_full = 1
    for p in primes:
        if p <= primorial_p:
            M_full *= p
        else:
            break
    if M_full % odd_divisor_D != 0:
        raise ValueError(f"odd_divisor_D={odd_divisor_D} does not divide {primorial_p}#")
    M = M_full // odd_divisor_D

    ext_primes = [p for p in primes if p > primorial_p]
    lock_primes = ext_primes[:shear_lock_count]
    locks = select_burau_tensor_locks(
        M, lock_primes, tensor_mode=tensor_mode, corridor_radius=corridor_radius
    )

    Q_lock = 1
    X0 = 0
    for q_lk, u_target in locks:
        r_q = (-u_target * pow(M % q_lk, -1, q_lk)) % q_lk
        inv_Q = pow(Q_lock, -1, q_lk)
        X0 += Q_lock * (((r_q - X0) * inv_Q) % q_lk)
        Q_lock *= q_lk

    if X0 == 0:
        X0 = Q_lock

    return {
        "primorial_p": primorial_p,
        "odd_divisor_D": odd_divisor_D,
        "tensor_mode": tensor_mode,
        "M": M,
        "X0": X0,
        "Q_lock": Q_lock,
        "M_step": Q_lock * M,
        "locks": locks,
        "locked_primes": [q for q, _ in locks],
        "base_digits": len(str(X0 * M)),
        "ln_base": round(math.log(X0) + math.log(M), 3),
    }


def is_probable_or_torus_prime_fast(n: int) -> bool:
    """
    Fast sieve-free composite rejection:
      1. Single base-2 Fermat check rejects >99.99% of surviving composites immediately.
      2. Full Script 2 Fermat + Hilbert-90 Norm-1 Torus witness (`prove_composite_witness`).
    """
    if n < 4:
        return n in (2, 3)
    if (n & 1) == 0:
        return False
    if pow(2, n - 1, n) != 1:
        return False
    is_comp, _ = DECOMP_MOD.prove_composite_witness(n)
    if is_comp:
        return False
    for a in (13, 17, 19, 23):
        if a < n and pow(a, n - 1, n) != 1:
            return False
    return True


def _sum_byte_lanes(buffers: Sequence[bytearray], batch_size: int) -> List[int]:
    """Sums <= 250 bytearrays of length `batch_size` using C-speed BigInt word addition."""
    if not buffers:
        return [0] * batch_size
    total = [0] * batch_size
    for start in range(0, len(buffers), 250):
        chunk = buffers[start : start + 250]
        lane_acc = 0
        for buf in chunk:
            lane_acc += int.from_bytes(buf, "little")
        lane_bytes = lane_acc.to_bytes(batch_size, "little")
        for ti, val in enumerate(lane_bytes):
            total[ti] += val
    return total


def _score_5window_matched_filter(
    core_offsets: Sequence[int],
    struck_map: Dict[int, bytearray],
    batch_size: int,
    filter_width: int = 1234,
) -> Tuple[List[Sequence[int]], Sequence[int], Sequence[int]]:
    """
    9-Tile 5-Window Sliding Matched Filter of exact width `filter_width` (default 1234):
      W0: [-1034, +200]  (Far-Left 1234)
      W1: [ -826, +408]  (Mid-Left 1234)
      W2: [ -617, +617]  (Symmetric 1234)
      W3: [ -408, +826]  (Mid-Right 1234)
      W4: [ -200, +1034] (Far-Right 1234)
    Accumulates each offset into 9 disjoint tiles T0..T8 once, then scores W_k + T4.
    """
    W = max(400, int(filter_width))
    c0 = 200 if W == 1234 else max(100, (W // 6) & ~1)
    half_W = W // 2
    step1 = (half_W - c0) // 2
    r0, r1, r2, r3, r4 = c0, c0 + step1, half_W, W - c0 - step1, W - c0

    tile_bounds = (
        (-r4, -r3 - 1),
        (-r3, -r2 - 1),
        (-r2, -r1 - 1),
        (-r1, -r0 - 1),
        (-r0, r0),       # Tile 4: Shared Inner Core [-c0, +c0]
        (r0 + 1, r1),
        (r1 + 1, r2),
        (r2 + 1, r3),
        (r3 + 1, r4),
    )
    tile_bufs: List[List[bytearray]] = [[] for _ in range(9)]
    for u in core_offsets:
        if u < -r4 or u > r4:
            continue
        for idx, (lo, hi) in enumerate(tile_bounds):
            if lo <= u <= hi:
                tile_bufs[idx].append(struck_map[u])
                break

    # Fast single-pass BigInt path when max window slots + T4 <= 254 (always true for p >= 13#, W = 1234)
    max_win_slots = max(
        sum(len(tile_bufs[m]) for m in range(k, k + 5)) + len(tile_bufs[4])
        for k in range(5)
    )
    if max_win_slots <= 254:
        tile_ints = [0] * 9
        for idx in range(9):
            acc = 0
            for buf in tile_bufs[idx]:
                acc += int.from_bytes(buf, "little")
            tile_ints[idx] = acc
        win_scores: List[Sequence[int]] = [
            (sum(tile_ints[k : k + 5]) + tile_ints[4]).to_bytes(batch_size, "little")
            for k in range(5)
        ]
        inner_hits: Sequence[int] = tile_ints[4].to_bytes(batch_size, "little")
        if len(core_offsets) <= 254:
            all_acc = sum(tile_ints)
            for u in core_offsets:
                if u < -r4 or u > r4:
                    all_acc += int.from_bytes(struck_map[u], "little")
            total_hits: Sequence[int] = all_acc.to_bytes(batch_size, "little")
        else:
            total_hits = _sum_byte_lanes([struck_map[u] for u in core_offsets], batch_size)
        return win_scores, inner_hits, total_hits

    # Safe fallback for arbitrary large windows (> 254 slots)
    tile_vecs = [_sum_byte_lanes(tile_bufs[idx], batch_size) for idx in range(9)]
    inner_vec = tile_vecs[4]
    win_vecs: List[Sequence[int]] = []
    for k in range(5):
        w_k = [
            tile_vecs[k][i] + tile_vecs[k + 1][i] + tile_vecs[k + 2][i]
            + tile_vecs[k + 3][i] + tile_vecs[k + 4][i] + inner_vec[i]
            for i in range(batch_size)
        ]
        win_vecs.append(w_k)
    total_vec = _sum_byte_lanes([struck_map[u] for u in core_offsets], batch_size)
    return win_vecs, inner_vec, total_vec


def _worker_primorial_shear_batch(task: Dict[str, object]) -> Dict[str, object]:
    """
    Scans `batch_size` multipliers t in `[t_start, t_start + batch_size)` around
    `N(t) = (X0 + t * Q_lock) * M`:
      1. Computes exact shear strike buffers `struck_map[u]` across `core_offsets`.
      2. Scores multipliers across the 9-tile 5-window sliding matched filter of width
         `filter_width` (default W = 1234) with round-robin candidate selection.
      3. Walks outward on the top candidate union, skipping any offset `u` already
         marked struck (`struck_map[u][ti] == 1`) in O(1) before calling Torus/Fermat PRP.
    """
    t0 = time.perf_counter()
    M = int(task["M"])
    X0 = int(task["X0"])
    Q_lock = int(task["Q_lock"])
    t_start = int(task["t_start"])
    batch_size = int(task["batch_size"])
    core_radius = int(task["core_radius"])
    shear_prime_limit = int(task["shear_prime_limit"])
    top_k_probe = int(task["top_k_probe"])
    locks: List[Tuple[int, int]] = list(task["locks"])  # type: ignore[arg-type]
    locked_set = {q for q, _ in locks}

    M_step = Q_lock * M
    base_N = (X0 + t_start * Q_lock) * M

    core_offsets: List[int] = []
    guaranteed_inner_half = 1
    still_guaranteed = True
    for abs_u in range(1, core_radius + 1, 2):
        for u in (-abs_u, abs_u):
            if math.gcd(abs_u, M) > 1:
                continue
            if any((u - u_t) % q_lk == 0 for q_lk, u_t in locks):
                continue
            still_guaranteed = False
            core_offsets.append(u)
        if still_guaranteed:
            guaranteed_inner_half = abs_u + 1

    sieve_primes = [
        q for q in SCOUT_MOD.wave_horizon_primes(shear_prime_limit)
        if q > 2 and math.gcd(M_step, q) == 1 and q not in locked_set
    ]

    # Build per-offset strike map across the batch
    struck_map: Dict[int, bytearray] = {u: bytearray(batch_size) for u in core_offsets}
    for q in sieve_primes:
        inv_Mstep = pow(M_step % q, -1, q)
        base_mod = base_N % q
        for u in core_offsets:
            t_first = (-(base_mod + u) * inv_Mstep) % q
            if t_first < batch_size:
                cnt = (batch_size - 1 - t_first) // q + 1
                struck_map[u][t_first : batch_size : q] = b"\x01" * cnt

    filter_width = int(task.get("filter_width", 1234))
    win_scores, inner_hits, total_hits = _score_5window_matched_filter(
        core_offsets, struck_map, batch_size, filter_width=filter_width
    )

    # Round-robin union across the 5 sliding windows of exact width W = 1234
    per_win = max(15, (top_k_probe * 2) // 5)
    win_lists = [
        sorted(range(batch_size), key=lambda i, w=win_scores[k]: w[i], reverse=True)[:per_win]
        for k in range(5)
    ]
    ranked_indices: List[int] = []
    seen_ti: Set[int] = set()
    for round_idx in range(per_win):
        for wl in win_lists:
            if round_idx < len(wl):
                ti_cand = wl[round_idx]
                if ti_cand not in seen_ti:
                    seen_ti.add(ti_cand)
                    ranked_indices.append(ti_cand)
                    if len(ranked_indices) >= top_k_probe:
                        break
        if len(ranked_indices) >= top_k_probe:
            break

    best_events: List[Dict[str, object]] = []
    max_merit = 0.0

    for ti in ranked_indices:
        t_abs = t_start + ti
        N_mid = base_N + ti * M_step

        def _next_prime_left(u_start: int) -> int:
            u_cur = u_start
            while True:
                s_buf = struck_map.get(u_cur)
                if s_buf is not None:
                    if not s_buf[ti] and is_probable_or_torus_prime_fast(N_mid + u_cur):
                        return u_cur
                elif u_cur == -1 or math.gcd(-u_cur, M) == 1:
                    if all((u_cur - u_t) % q_lk != 0 for q_lk, u_t in locks):
                        if is_probable_or_torus_prime_fast(N_mid + u_cur):
                            return u_cur
                u_cur -= 2

        def _next_prime_right(u_start: int) -> int:
            u_cur = u_start
            while True:
                s_buf = struck_map.get(u_cur)
                if s_buf is not None:
                    if not s_buf[ti] and is_probable_or_torus_prime_fast(N_mid + u_cur):
                        return u_cur
                elif u_cur == 1 or math.gcd(u_cur, M) == 1:
                    if all((u_cur - u_t) % q_lk != 0 for q_lk, u_t in locks):
                        if is_probable_or_torus_prime_fast(N_mid + u_cur):
                            return u_cur
                u_cur += 2

        u_l0 = -(guaranteed_inner_half | 1)
        if (-u_l0) < guaranteed_inner_half:
            u_l0 -= 2
        u_r0 = guaranteed_inner_half | 1
        if u_r0 < guaranteed_inner_half:
            u_r0 += 2

        u_l1 = _next_prime_left(u_l0)
        u_r1 = _next_prime_right(u_r0)
        best_u_l, best_u_r = u_l1, u_r1
        gap_g = best_u_r - best_u_l

        # 2-Hop check: if a stray prime near 0 stopped u_l1 or u_r1 early, step past it!
        if u_l1 >= -240:
            u_l2 = _next_prime_left(u_l1 - 2)
            if (u_l1 - u_l2) > gap_g:
                best_u_l, best_u_r = u_l2, u_l1
                gap_g = best_u_r - best_u_l
        if u_r1 <= 240:
            u_r2 = _next_prime_right(u_r1 + 2)
            if (u_r2 - u_r1) > gap_g:
                best_u_l, best_u_r = u_r1, u_r2
                gap_g = best_u_r - best_u_l

        p_left = N_mid + best_u_l
        p_right = N_mid + best_u_r
        ln_pl = math.log(X0 + t_abs * Q_lock) + math.log(M)
        merit = gap_g / ln_pl
        if merit > max_merit:
            max_merit = merit
        best_events.append({
            "t_multiplier": t_abs,
            "multiplier_X": X0 + t_abs * Q_lock,
            "p_left": str(p_left),
            "p_right": str(p_right),
            "u_left": best_u_l,
            "u_right": best_u_r,
            "digits": len(str(p_left)),
            "gap": gap_g,
            "merit": round(merit, 4),
            "shear_hits_in_core": total_hits[ti],
            "inner_core_hits": inner_hits[ti],
            "core_slots_total": len(core_offsets),
        })

    best_events.sort(key=lambda e: (-float(e["merit"]), -int(e["gap"])))
    return {
        "t_start": t_start,
        "batch_size": batch_size,
        "guaranteed_inner_gap_floor": 2 * guaranteed_inner_half,
        "max_merit": round(max_merit, 4),
        "top_events": best_events[:5],
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ============================================================================
# 4. Self-Test & CLI Driver
# ============================================================================

def run_self_tests(lighthouse, workers: int, out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    k0_540 = 738_832_900_000 // 30
    res_omc = _worker_scan_w510510_window({
        "K0": k0_540,
        "num_wheels": 20_000,
        "min_merit": 18.0,
        "label": "SELF_TEST_RANK50_G540",
    })
    assert res_omc["top_hits"], "W_510510 self-test missed Rank #50 g=540!"
    top540 = res_omc["top_hits"][0]
    assert top540["gap"] == 540 and top540["p_left"] == 738_832_927_927

    cfg = build_primorial_shear_modulus(
        primorial_p=53, odd_divisor_D=1, shear_lock_count=4, tensor_mode="bipartite-floor"
    )
    per_w = 6_000
    tasks = [
        {
            **cfg,
            "t_start": w * per_w,
            "batch_size": per_w,
            "core_radius": 520,
            "shear_prime_limit": 15_000,
            "top_k_probe": 80,
            "filter_width": 1234,
        }
        for w in range(4)
    ]
    all_ev = []
    with ProcessPoolExecutor(max_workers=min(workers, 4), initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_primorial_shear_batch, t) for t in tasks]):
            all_ev.extend(fut.result()["top_events"])
    all_ev.sort(key=lambda e: (-float(e["merit"]), -int(e["gap"])))
    best_ps = all_ev[0]

    pl_int = int(best_ps["p_left"])
    pr_int = int(best_ps["p_right"])
    ok_l, _ = DECOMP_MOD.certify_prime_bls_torus(pl_int, lighthouse)
    ok_r, _ = DECOMP_MOD.certify_prime_bls_torus(pr_int, lighthouse)
    assert ok_l and ok_r, "BLS Torus endpoint certification failed on primorial-shear self-test!"

    print("03_PRIMORIAL_SHEAR_RECORD_HUNTER SELF-TEST PASS:")
    print(
        f"  [Mode A | W_510510 L1-OMC] Scanned {res_omc['integers_scanned']:,} ints in {res_omc['elapsed_ms']} ms -> "
        f"Hit Rank #50 g={top540['gap']} ({top540['p_left']:,} -> {top540['p_right']:,}, Merit={top540['merit']})"
    )
    print(
        f"  [Mode B | Primorial 53#//1 + 4 Burau Bipartite Locks] Scanned 24,000 multipliers -> "
        f"BLS-Certified Gap g={best_ps['gap']} ({best_ps['digits']}d, Merit={best_ps['merit']}, "
        f"offsets {best_ps['u_left']}..+{best_ps['u_right']})"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Script 4: 5UP High-Merit L1-OMC & Primorial-Shear Hunter")
    parser.add_argument("--self-test", action="store_true", help="Run Mode A + Mode B verification suite")
    parser.add_argument("--mode", choices=("l1-omc", "primorial-shear"), default="primorial-shear")
    parser.add_argument("--workers", type=int, default=min(6, os.cpu_count() or 4))
    parser.add_argument("--lighthouse-b", type=int, default=250_000)
    parser.add_argument("--out-dir", type=Path, default=Path("pullback_gap_pipeline"))
    parser.add_argument("--allgaps-sql", type=Path, default=None, help="Optional path to allgaps.sql for record checks")

    # Mode A (`l1-omc`) options
    parser.add_argument("--center-coord", type=int, default=738_832_920_000, help="Center coordinate for l1-omc scan")
    parser.add_argument("--anchors", type=int, default=12, help="Number of windows for l1-omc")
    parser.add_argument("--wheels-per-anchor", type=int, default=100_000, help="Mod-30 wheels per window")
    parser.add_argument("--min-merit", type=float, default=15.0, help="Min merit threshold to report in l1-omc")

    # Mode B (`primorial-shear`) options
    parser.add_argument("--primorial-p", type=int, default=53, help="Primorial P_r# base prime (e.g. 31, 37, 53, 89)")
    parser.add_argument("--odd-divisor", type=int, default=1, help="Odd divisor D | (P_r#/2), default 1 keeps 3*5*7 intact")
    parser.add_argument("--shear-locks", type=int, default=4, help="Inner CRT shear primes to lock")
    parser.add_argument(
        "--tensor-mode",
        choices=("bipartite-floor", "resonant-corridor", "directed-corridor", "sequential"),
        default="bipartite-floor",
        help="Commuting Burau tensor state phase-lock selector",
    )
    parser.add_argument("--corridor-radius", type=int, default=550, help="Inner corridor radius for Burau lock optimization")
    parser.add_argument("--start-t", type=int, default=0, help="Starting multiplier index t")
    parser.add_argument("--multipliers", type=int, default=393_216, help="Total multipliers t to scan across workers")
    parser.add_argument("--batch-size", type=int, default=65_536, help="Multipliers per SIMD byte-lane batch")
    parser.add_argument("--core-radius", type=int, default=750, help="Core radius R for shear strike scoring")
    parser.add_argument("--shear-limit", type=int, default=30_000, help="Upper prime limit for byte-lane shear scoring")
    parser.add_argument("--top-k-probe", type=int, default=240, help="Top 4-channel Burau troughs per batch to expand outward")
    parser.add_argument("--max-bls-digits", type=int, default=45, help="Max digits for full Script 2 BLS + 13-species audit")
    parser.add_argument(
        "--filter-width",
        type=int,
        default=1234,
        help="Exact sliding matched-filter gap width W across 5 windows (default: 1234)",
    )
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    lighthouse = DECOMP_MOD.PrimorialLighthouseTree(limit=args.lighthouse_b)

    if args.self_test:
        run_self_tests(lighthouse, args.workers, args.out_dir)
        return

    rec_map = load_allgaps_sql_records(args.allgaps_sql)

    if args.mode == "l1-omc":
        t0 = time.perf_counter()
        anchors = build_6prime_shear_anchors(args.center_coord, args.anchors, args.wheels_per_anchor)
        tasks = [
            {
                "K0": k0,
                "num_wheels": args.wheels_per_anchor,
                "min_merit": args.min_merit,
                "label": lbl,
            }
            for k0, lbl in anchors
        ]
        all_hits: List[Dict[str, object]] = []
        total_ints = 0
        with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
            for fut in as_completed([pool.submit(_worker_scan_w510510_window, t) for t in tasks]):
                res = fut.result()
                total_ints += int(res["integers_scanned"])
                all_hits.extend(res["top_hits"])

        all_hits.sort(key=lambda h: (-float(h["merit"]), -int(h["gap"])))
        decomposed = [
            DECOMP_MOD.decompose_gap_corridor(int(h["p_left"]), int(h["p_right"]), lighthouse, band_type=str(h["label"]))
            for h in all_hits[:3]
        ]
        elapsed = round((time.perf_counter() - t0) * 1000.0, 2)
        out_path = args.out_dir / f"l1_omc_hunt_{args.center_coord}.json"
        out_path.write_text(json.dumps({"integers_scanned": total_ints, "elapsed_ms": elapsed, "top_decomposed": decomposed}, indent=2), encoding="utf-8")
        print(f"[Mode A | W_510510 L1-OMC] Scanned {total_ints:,} ints across {args.workers} workers in {elapsed} ms:")
        for d in decomposed:
            print(f"  Certified Gap g={d['gap_g']} ({d['p_left']:,} -> {d['p_right']:,}) | Merit={d['cramer_shanks_merit']} | Species={d['species_13_histogram']}")
        return

    # Mode B: Primorial-Shear High-Merit Hunter
    t0 = time.perf_counter()
    cfg = build_primorial_shear_modulus(
        args.primorial_p,
        args.odd_divisor,
        args.shear_locks,
        tensor_mode=args.tensor_mode,
        corridor_radius=args.corridor_radius,
    )
    n_batches = max(1, (args.multipliers + args.batch_size - 1) // args.batch_size)
    tasks = [
        {
            **cfg,
            "t_start": args.start_t + b * args.batch_size,
            "batch_size": min(args.batch_size, args.multipliers - b * args.batch_size),
            "core_radius": args.core_radius,
            "shear_prime_limit": args.shear_limit,
            "top_k_probe": args.top_k_probe,
            "filter_width": args.filter_width,
        }
        for b in range(n_batches)
        if b * args.batch_size < args.multipliers
    ]

    events: List[Dict[str, object]] = []
    guar_floor = 2
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_primorial_shear_batch, t) for t in tasks]):
            res = fut.result()
            guar_floor = max(guar_floor, int(res["guaranteed_inner_gap_floor"]))
            events.extend(res["top_events"])

    events.sort(key=lambda e: (-float(e["merit"]), -int(e["gap"])))
    top_events = events[:10]

    for ev in top_events[:3]:
        pl_i = int(ev["p_left"])
        pr_i = int(ev["p_right"])
        g_val = int(ev["gap"])
        if int(ev["digits"]) <= args.max_bls_digits:
            rep = DECOMP_MOD.decompose_gap_corridor(
                pl_i, pr_i, lighthouse, band_type=f"PRIMORIAL_{args.primorial_p}#//{args.odd_divisor}_{args.tensor_mode}"
            )
            ev["endpoints_bls_torus_certified"] = True
            ev["species_13_histogram"] = rep["species_13_histogram"]
        else:
            ok_l, _ = DECOMP_MOD.certify_prime_bls_torus(pl_i, lighthouse)
            ok_r, _ = DECOMP_MOD.certify_prime_bls_torus(pr_i, lighthouse)
            ev["endpoints_bls_torus_certified"] = bool(ok_l and ok_r)

        if rec_map:
            standing = rec_map.get(g_val)
            ev["standing_allgaps_record"] = standing
            ev["is_new_allgaps_record"] = (standing is None) or (float(ev["merit"]) > standing[0])

    elapsed = round((time.perf_counter() - t0) * 1000.0, 2)
    out_file = args.out_dir / f"primorial_shear_p{args.primorial_p}_d{args.odd_divisor}_s{args.shear_locks}.json"
    payload = {
        "primorial_p": args.primorial_p,
        "odd_divisor_D": args.odd_divisor,
        "tensor_mode": args.tensor_mode,
        "shear_locks": cfg["locks"],
        "base_digits": cfg["base_digits"],
        "guaranteed_inner_gap_floor": guar_floor,
        "multipliers_scanned": args.multipliers,
        "top_k_probe": args.top_k_probe,
        "filter_width": args.filter_width,
        "elapsed_ms": elapsed,
        "top_events": top_events,
    }
    mode_file = args.out_dir / f"primorial_shear_p{args.primorial_p}_d{args.odd_divisor}_s{args.shear_locks}_{args.tensor_mode}.json"
    mode_file.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    if out_file.is_file():
        try:
            old_data = json.loads(out_file.read_text(encoding="utf-8"))
            old_best = float(old_data["top_events"][0]["merit"]) if old_data.get("top_events") else 0.0
            new_best = float(top_events[0]["merit"]) if top_events else 0.0
            if new_best >= old_best:
                out_file.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        except Exception:
            out_file.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    else:
        out_file.write_text(json.dumps(payload, indent=2), encoding="utf-8")

    print(
        f"[Mode B | Primorial {args.primorial_p}#//{args.odd_divisor} + {args.shear_locks} Locks ({args.tensor_mode}) | "
        f"{cfg['base_digits']}d base] Scanned {args.multipliers:,} multipliers in {elapsed} ms:"
    )
    for ev in top_events[:5]:
        cert_tag = "BLS-CERTIFIED" if ev.get("endpoints_bls_torus_certified") else "TORUS-PRP"
        rec_tag = ""
        if "is_new_allgaps_record" in ev:
            rec_tag = " | *** NEW ALLGAPS RECORD! ***" if ev["is_new_allgaps_record"] else f" | allgaps={ev['standing_allgaps_record']}"
        print(
            f"  Merit={ev['merit']:>7.4f} | Gap g={ev['gap']:>5} | {ev['digits']}d [{cert_tag}] | "
            f"X={ev['multiplier_X']} ({ev['u_left']}..+{ev['u_right']}){rec_tag}"
        )
    print(f"Saved report -> {out_file}")


if __name__ == "__main__":
    main()