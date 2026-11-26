#!/usr/bin/env python3
"""
06_dual_fibonacci_gear_lucas_gap_audit.py
Research Path Step 6: Tandem Dual Fibonacci Gear Integration
  - Gear 1 (Linear / Exact Gear: F_n, Q=[[0,1],[1,1]], S_1(t))
  - Gear 2 (Square / Pseudo Gear: F_n^2, A_2 3x3 matrix, S_2(t), Model B rho_B(F_n^{2b})=1)
  - Lucas Limiters (L_n pocket interleaving, 4-Step Lucas Escape on BOTH gears, stride-h recurrence)
  - Catalan Tooth Weighting c(X) = chi_4(X) / X^2 & Exact Species on Coset-Clean Rough Carriers (#039/#071)
  - Squarorial Second-Timing Lock (#037) + Corrected Multi-Hit Stage 5 Parseval E_2 (#053)

Strict 5UP / S1-Dextop Rules:
- Pure P-ven V2 Wave-Segment prime engine (zero Eratosthenes sieves)
- Exact integer arithmetic for all gear updates, Lucas escapes, Catalan signs, and P-ven bisections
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
import time
from typing import Dict, List, Tuple


# ============================================================================
# 1. P-ven V2 Wave-Segment Prime Horizon, Exact Roots & Deterministic Primality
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


def is_prime_det(n: int) -> bool:
    """Deterministic Miller-Rabin for n < 3.317e24 (exact integer arithmetic)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def chi4(n: int) -> int:
    if (n & 1) == 0:
        return 0
    return 1 if (n & 3) == 1 else -1


# ============================================================================
# 2. Both Fibonacci Gears (Gear 1 Linear + Gear 2 Square) & Lucas Limiters
# ============================================================================
def build_dual_gears(max_n: int = 120) -> Tuple[List[int], List[int], List[int]]:
    """
    Constructs via exact matrix step operators (#044-#046):
      - Gear 1 (Linear): (a, b) -> (b, a + b) yielding F_n
      - Gear 2 (Square): (u, v, w) -> (w, v + w, u + 2v + w) yielding F_n^2
      - Lucas Limiter:   L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n
    """
    F = [0, 1]
    L = [2, 1]
    g1_a, g1_b = 0, 1
    g2_u, g2_v, g2_w = 0, 0, 1
    F2 = [0, 1]

    for n in range(1, max_n):
        g1_a, g1_b = g1_b, g1_a + g1_b
        F.append(g1_b)
        L.append(L[-1] + L[-2])
        g2_u, g2_v, g2_w = g2_w, g2_v + g2_w, g2_u + 2 * g2_v + g2_w
        assert g2_w == g1_b * g1_b, f"Gear-2 matrix drift at n={n+1}!"
        F2.append(g2_w)

    for n in range(2, max_n - 5):
        assert F[n + 2] * F[n] - F[n + 1] ** 2 == (-1) ** (n + 1)
        assert F2[n + 3] + F2[n] == 2 * (F2[n + 2] + F2[n + 1])
        assert F2[n + 1] - F2[n] == F[n - 1] * F[n + 2]
        assert F2[n + 2] - F2[n] == F[n + 1] * L[n + 1]
        assert F2[n + 4] - F2[n] == 3 * F[n + 2] * L[n + 2]
        if n >= 4:
            assert F[n] < L[n - 1] < F[n + 1] < L[n]
        if n >= 3:
            sq_cap = math.isqrt(F2[n + 1] - 1) - math.isqrt(F2[n])
            assert sq_cap == F[n - 1] - 1

    assert L[12] == 322
    for j in range(5):
        a0, a1, a2 = F[6 + 12 * j], F[6 + 12 * (j + 1)], F[6 + 12 * (j + 2)]
        assert a2 == 322 * a1 - a0
        g0, g1, g2 = a1 - a0 - 1, a2 - a1 - 1, F[6 + 12 * (j + 3)] - a2 - 1
        assert g2 == 322 * g1 - g0 + 320

    return F, F2, L


FIB, FIB2, LUC = build_dual_gears(120)
SMALL_PRIMES_100 = wave_horizon_primes(100)


def stage_info(s: int) -> Tuple[List[int], int, int, int]:
    ps = SMALL_PRIMES_100[:s]
    W = 1
    for p in ps:
        W *= p
    return ps, ps[-1], SMALL_PRIMES_100[s], W


def _init_worker() -> None:
    try:
        os.nice(5)
    except OSError:
        pass


# ============================================================================
# 3. PART 1: Gear-1 + Gear-2 + Lucas-Limiter Pocket Placement & Shell Audit
# ============================================================================
def audit_record_gap_dual_gears(
    label: str,
    p_left: int,
    p_right: int,
    stage_s: int,
) -> Dict[str, object]:
    g = p_right - p_left
    _, p_s, _, W_s = stage_info(stage_s)
    Sq_s = W_s * W_s

    k_g1 = max(i for i in range(len(FIB)) if FIB[i] <= p_left)
    m_g2 = max(i for i in range(len(FIB2)) if FIB2[i] <= p_left)
    r_g3 = max(i for i in range(len(FIB)) if FIB[i] ** 3 <= p_left)
    lucas_half = "UPPER(L_{k-1}..F_{k+1})" if p_left >= LUC[k_g1 - 1] else "LOWER(F_k..L_{k-1})"
    g2_shell_sq_cap = FIB[m_g2 - 1] - 1

    raw_g1_in_gap = sum(1 for n in range(2, 40) if 2 * FIB[n] < g)
    raw_g2_in_gap = sum(1 for n in range(2, 40) if 2 * FIB2[n] < g)
    raw_g1_first_n = next((n for n in range(2, 85) if is_prime_det(p_left + 2 * FIB[n])), -1)
    raw_g2_first_n = next((n for n in range(2, 85) if is_prime_det(p_left + 2 * FIB2[n])), -1)

    assert math.gcd(p_left, W_s) == 1
    w_g1_primes: List[int] = []
    w_g2_primes: List[int] = []
    sq_g1_primes: List[int] = []
    sq_g2_primes: List[int] = []
    g1_esc_checked = 0
    g2_esc_checked = 0
    catalan_g1_signed_sum = 0.0
    catalan_g2_signed_sum = 0.0

    test_primes = [q for q in SMALL_PRIMES_100 if q > p_s][:12]
    N_TEETH = 32
    for n in range(2, N_TEETH + 2):
        y1 = p_left + W_s * FIB[n]
        y2 = p_left + W_s * FIB2[n]
        s1 = p_left + Sq_s * FIB[n]
        s2 = p_left + Sq_s * FIB2[n]

        assert math.gcd(y1, W_s) == 1 and math.gcd(y2, W_s) == 1
        assert math.gcd(s1, W_s) == 1 and math.gcd(s2, W_s) == 1
        exp_chi_w = chi4(p_left) * (1 if (n % 3 == 0) else -1)
        assert chi4(y1) == exp_chi_w and chi4(y2) == exp_chi_w
        assert chi4(s1) == chi4(p_left) and chi4(s2) == chi4(p_left)

        catalan_g1_signed_sum += chi4(y1) / (y1 * y1)
        catalan_g2_signed_sum += chi4(y2) / (y2 * y2)

        if is_prime_det(y1):
            w_g1_primes.append(n)
        if is_prime_det(y2):
            w_g2_primes.append(n)
        if is_prime_det(s1):
            sq_g1_primes.append(n)
        if is_prime_det(s2):
            sq_g2_primes.append(n)

        y1_2, y1_3, y1_4 = p_left + W_s * FIB[n + 2], p_left + W_s * FIB[n + 3], p_left + W_s * FIB[n + 4]
        y2_2, y2_4 = p_left + W_s * FIB2[n + 2], p_left + W_s * FIB2[n + 4]
        for q in test_primes:
            if y1 % q == 0 and (y1_2 % q == 0 or y1_3 % q == 0):
                assert y1_4 % q != 0, f"Gear-1 4-step Lucas escape failed at q={q}, n={n}!"
                g1_esc_checked += 1
            if y2 % q == 0 and y2_2 % q == 0:
                assert y2_4 % q != 0, f"Gear-2 4-step Lucas-Square escape failed at q={q}, n={n}!"
                g2_esc_checked += 1

    w_g1_1st = w_g1_primes[0] if w_g1_primes else -1
    w_g2_1st = w_g2_primes[0] if w_g2_primes else -1
    tandem_1st = min(x for x in (w_g1_1st, w_g2_1st) if x > 0) if (w_g1_1st > 0 or w_g2_1st > 0) else -1

    return {
        "label": label,
        "p_left": p_left,
        "p_right": p_right,
        "gap_g": g,
        "p_left_mod6": p_left % 6,
        "stage_s": stage_s,
        "W_s": W_s,
        "g1_pocket_k": k_g1,
        "lucas_half": lucas_half,
        "g2_pocket_m": m_g2,
        "g3_pocket_r": r_g3,
        "g2_shell_pseudosq_cap": g2_shell_sq_cap,
        "raw_g1_in_gap": raw_g1_in_gap,
        "raw_g2_in_gap": raw_g2_in_gap,
        "raw_g1_1st_prime_n": raw_g1_first_n,
        "raw_g2_1st_prime_n": raw_g2_first_n,
        "clean_W_g1_primes_in_32": len(w_g1_primes),
        "clean_W_g2_primes_in_32": len(w_g2_primes),
        "clean_W_g1_1st_n": w_g1_1st,
        "clean_W_g2_1st_n": w_g2_1st,
        "clean_W_tandem_1st_n": tandem_1st,
        "clean_Sq_g1_primes_in_32": len(sq_g1_primes),
        "clean_Sq_g2_primes_in_32": len(sq_g2_primes),
        "g1_lucas_escapes_verified": g1_esc_checked,
        "g2_lucas_sq_escapes_verified": g2_esc_checked,
        "catalan_g1_signed_mass_e12": round(catalan_g1_signed_sum * 1e12, 6),
        "catalan_g2_signed_mass_e12": round(catalan_g2_signed_sum * 1e12, 6),
    }


# ============================================================================
# 4. PART 2 WORKER: Dual-Gear + Lucas-Limiter Prime-Escape Benchmark at Scale X
# ============================================================================
def _worker_dual_gear_scale_escape(task: Dict[str, object]) -> Dict[str, object]:
    scale_X = int(task["scale_X"])
    stage_s = int(task["stage_s"])
    n_anchors = int(task["n_anchors"])
    max_teeth = int(task["max_teeth"])

    _, _, _, W_s = stage_info(stage_s)
    assert scale_X >= W_s

    anchors: List[int] = []
    cur = scale_X | 1
    while len(anchors) < n_anchors:
        if math.gcd(cur, W_s) == 1 and is_prime_det(cur):
            anchors.append(cur)
        cur += 2

    g1_hits_per_anchor: List[int] = []
    g2_hits_per_anchor: List[int] = []
    tandem_hits_per_anchor: List[int] = []
    g1_first_list: List[int] = []
    g2_first_list: List[int] = []
    tandem_first_list: List[int] = []
    raw_g2_hits_mod3_1 = 0
    raw_g2_hits_mod3_2 = 0
    cnt_mod3_1 = 0
    cnt_mod3_2 = 0
    tandem_zero_escapes = 0
    g1_zero_escapes = 0
    g2_zero_escapes = 0

    for p0 in anchors:
        h1 = 0
        h2 = 0
        f1 = -1
        f2 = -1
        r2_hits = 0
        for n in range(2, 2 + max_teeth):
            if is_prime_det(p0 + W_s * FIB[n]):
                h1 += 1
                if f1 < 0:
                    f1 = n
            if is_prime_det(p0 + W_s * FIB2[n]):
                h2 += 1
                if f2 < 0:
                    f2 = n
            if is_prime_det(p0 + 2 * FIB2[n]):
                r2_hits += 1

        if p0 % 3 == 1:
            cnt_mod3_1 += 1
            raw_g2_hits_mod3_1 += r2_hits
        else:
            cnt_mod3_2 += 1
            raw_g2_hits_mod3_2 += r2_hits

        g1_hits_per_anchor.append(h1)
        g2_hits_per_anchor.append(h2)
        tandem_hits_per_anchor.append(h1 + h2)
        if f1 < 0:
            g1_zero_escapes += 1
        else:
            g1_first_list.append(f1)
        if f2 < 0:
            g2_zero_escapes += 1
        else:
            g2_first_list.append(f2)
        if f1 < 0 and f2 < 0:
            tandem_zero_escapes += 1
        else:
            tandem_first_list.append(min(x for x in (f1, f2) if x > 0))

    return {
        "scale_X": scale_X,
        "stage_s": stage_s,
        "W_s": W_s,
        "n_anchors": n_anchors,
        "teeth_per_gear": max_teeth,
        "g1_mean_primes": round(sum(g1_hits_per_anchor) / n_anchors, 2),
        "g2_mean_primes": round(sum(g2_hits_per_anchor) / n_anchors, 2),
        "tandem_mean_primes": round(sum(tandem_hits_per_anchor) / n_anchors, 2),
        "g1_mean_first_n": round(sum(g1_first_list) / max(1, len(g1_first_list)), 2),
        "g2_mean_first_n": round(sum(g2_first_list) / max(1, len(g2_first_list)), 2),
        "tandem_mean_first_n": round(sum(tandem_first_list) / max(1, len(tandem_first_list)), 2),
        "tandem_max_first_n": max(tandem_first_list) if tandem_first_list else -1,
        "g1_zero_escapes": g1_zero_escapes,
        "g2_zero_escapes": g2_zero_escapes,
        "tandem_zero_escapes": tandem_zero_escapes,
        "raw_g2_mean_when_p0_mod3_eq_1": round(raw_g2_hits_mod3_1 / max(1, cnt_mod3_1), 2),
        "raw_g2_mean_when_p0_mod3_eq_2": round(raw_g2_hits_mod3_2 / max(1, cnt_mod3_2), 2),
    }


# ============================================================================
# 5. PART 3 WORKER: Corrected Multi-Hit Stage 5 Parseval E_2 on Complete 7!-Waves
# ============================================================================
def _worker_fixed_complete_wave_parseval(task: Dict[str, object]) -> Dict[str, object]:
    scale_X = int(task["scale_X"])
    A = 5040
    W = 210
    Gamma = A // W
    _, U_W, _ = primorial_bootstrap_210()
    P_N = Gamma * len(U_W)
    q1 = 11
    j_base = max(1, scale_X // A)
    u_slots = [c * W + a for c in range(Gamma) for a in U_W]
    offset_to_idx = {u: idx for idx, u in enumerate(u_slots)}

    max_hi = (j_base + q1) * A
    odd_primes_root = [p for p in wave_horizon_primes(math.isqrt(max_hi) + 10) if p >= 3]

    e2_over_rz_list: List[float] = []
    comb_exc_per_rz_list: List[float] = []
    max_hq_seen = 0
    primes_list: List[int] = []
    rz_list: List[int] = []

    for s in range(q1):
        j = j_base + s
        lo_w = j * A
        hi_w = (j + 1) * A - 1
        z3 = iroot(hi_w, 3)
        s2 = math.isqrt(hi_w)

        dyn_dead = bytearray(P_N)
        bp2_rz_hit = bytearray(P_N)
        for p in odd_primes_root:
            if p <= 7:
                continue
            if p > z3:
                break
            r0 = (-lo_w) % p
            for off in range(r0, A, p):
                idx = offset_to_idx.get(off)
                if idx is not None:
                    dyn_dead[idx] = 1

        rz_cnt = sum(1 for v in dyn_dead if v == 0)
        sum_hq = 0
        sum_hq_sq = 0
        sum_hq_over_q = 0.0
        harm_bp2 = 0.0
        quad_bp2 = 0.0

        for q in odd_primes_root:
            if q <= z3:
                continue
            if q > s2:
                break
            inv_q = 1.0 / q
            harm_bp2 += inv_q
            quad_bp2 += inv_q * inv_q
            r0 = (-lo_w) % q
            hq = 0
            for off in range(r0, A, q):
                idx = offset_to_idx.get(off)
                if idx is not None and dyn_dead[idx] == 0:
                    bp2_rz_hit[idx] = 1
                    hq += 1
            if hq > 0:
                sum_hq += hq
                sum_hq_sq += hq * hq
                sum_hq_over_q += hq * inv_q
                if hq > max_hq_seen:
                    max_hq_seen = hq

        e2_exact = sum_hq_sq - 2.0 * rz_cnt * sum_hq_over_q + (rz_cnt * rz_cnt) * quad_bp2
        assert e2_exact >= -1e-9, f"Parseval E_2 must be >= 0! Got {e2_exact}"
        comb_exc = sum_hq - rz_cnt * harm_bp2
        primes_cnt = rz_cnt - sum(bp2_rz_hit)

        rz_list.append(rz_cnt)
        primes_list.append(primes_cnt)
        e2_over_rz_list.append(e2_exact / rz_cnt)
        comb_exc_per_rz_list.append(comb_exc / rz_cnt)

    return {
        "scale_X": scale_X,
        "j_base": j_base,
        "local_z3": iroot((j_base + 1) * A - 1, 3),
        "local_s2": math.isqrt((j_base + 1) * A - 1),
        "max_bp2_hq_in_wave": max_hq_seen,
        "mean_rz_per_wave": round(sum(rz_list) / q1, 2),
        "mean_primes_per_wave": round(sum(primes_list) / q1, 2),
        "min_primes_per_wave": min(primes_list),
        "true_e2_over_rz_mean": round(sum(e2_over_rz_list) / q1, 4),
        "true_e2_over_rz_max": round(max(e2_over_rz_list), 4),
        "comb_excess_per_rz_mean": round(sum(comb_exc_per_rz_list) / q1, 4),
    }


RECORD_GAPS: List[Tuple[str, int, int, int]] = [
    ("Record_g34_4d",   1_327,           1_361,           4),
    ("Record_g72_5d",   31_397,          31_469,          4),
    ("Record_g112_6d",  370_261,         370_373,         4),
    ("Record_g148_7d",  2_010_733,       2_010_881,       4),
    ("Record_g222_9d",  122_164_747,     122_164_969,     5),
    ("Record_g282_9d",  436_273_009,     436_273_291,     5),
    ("Record_g540_12d", 738_832_927_927, 738_832_928_467, 5),
]


def main() -> None:
    parser = argparse.ArgumentParser(
        description="5UP Step 6: Tandem Dual Fibonacci Gears (Linear + Square) + Lucas Limiters + Catalan Audit"
    )
    parser.add_argument("--self-test", action="store_true", help="Fast verification on 25 anchors / scales <= 10^6")
    parser.add_argument("--anchors", type=int, default=200, help="Consecutive prime anchors per scale in Part 2")
    parser.add_argument("--teeth", type=int, default=24, help="Teeth n=2..teeth+1 per gear in Part 2")
    parser.add_argument("--workers", type=int, default=min(6, os.cpu_count() or 4))
    parser.add_argument("--out-dir", type=Path, default=Path("."))
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    p1_rows: List[Dict[str, object]] = []
    print("=== [PART 1] DUAL FIBONACCI GEARS (GEAR 1 LINEAR + GEAR 2 SQUARE) + LUCAS ESCAPE ON RECORD GAPS ===")
    for lbl, pl, pr, st in RECORD_GAPS:
        r = audit_record_gap_dual_gears(lbl, pl, pr, st)
        p1_rows.append(r)
        print(
            f"  {r['label']:15s} (mod6={r['p_left_mod6']}) | G1 k={r['g1_pocket_k']:2d} G2 m={r['g2_pocket_m']:2d} "
            f"(SqCap={r['g2_shell_pseudosq_cap']:>6,}) | Clean W_{r['stage_s']} Primes/32: "
            f"G1={r['clean_W_g1_primes_in_32']:2d}(1st n={r['clean_W_g1_1st_n']:2d}) "
            f"G2={r['clean_W_g2_primes_in_32']:2d}(1st n={r['clean_W_g2_1st_n']:2d}) "
            f"Tandem1st=n{r['clean_W_tandem_1st_n']:2d} | 4-StepEsc: G1={r['g1_lucas_escapes_verified']:2d}, G2={r['g2_lucas_sq_escapes_verified']:2d}"
        )

    scales = [100_000, 1_000_000] if args.self_test else [100_000, 1_000_000, 10_000_000, 100_000_000, 1_000_000_000]
    n_anc = 25 if args.self_test else args.anchors
    teeth = 18 if args.self_test else args.teeth
    tasks_p2 = [{"scale_X": sc, "stage_s": 4, "n_anchors": n_anc, "max_teeth": teeth} for sc in scales]

    p2_rows: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_dual_gear_scale_escape, t) for t in tasks_p2]):
            p2_rows.append(fut.result())
    p2_rows.sort(key=lambda r: int(r["scale_X"]))

    print(f"\n=== [PART 2] TANDEM DUAL-GEAR ESCAPE BENCHMARK ({n_anc} PRIME ANCHORS/SCALE, {teeth} TEETH/GEAR, W_4=210) ===")
    for r in p2_rows:
        print(
            f"  X={r['scale_X']:>13,} | MeanPrimes: G1={r['g1_mean_primes']:4.2f}, G2={r['g2_mean_primes']:4.2f}, "
            f"Tandem={r['tandem_mean_primes']:4.2f} | Mean1stTooth: G1=n{r['g1_mean_first_n']:4.1f}, "
            f"G2=n{r['g2_mean_first_n']:4.1f}, Tandem=n{r['tandem_mean_first_n']:4.1f} (max=n{r['tandem_max_first_n']:2d}, "
            f"0-esc={r['tandem_zero_escapes']}) | RawG2 Mod3 Split: p%3=1->{r['raw_g2_mean_when_p0_mod3_eq_1']:4.2f} vs p%3=2->{r['raw_g2_mean_when_p0_mod3_eq_2']:4.2f}"
        )

    tasks_p3 = [{"scale_X": sc} for sc in scales]
    p3_rows: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_fixed_complete_wave_parseval, t) for t in tasks_p3]):
            p3_rows.append(fut.result())
    p3_rows.sort(key=lambda r: int(r["scale_X"]))

    print("\n=== [PART 3] CORRECTED MULTI-HIT STAGE 5 PARSEVAL E_2 / |R_z| ON COMPLETE 7!-WAVES (ALL E_2 >= 0!) ===")
    for r in p3_rows:
        print(
            f"  X={r['scale_X']:>13,} (j={r['j_base']:>7,}, z3={r['local_z3']:4d}, max h_q={r['max_bp2_hq_in_wave']:2d}) | "
            f"Mean R_z={r['mean_rz_per_wave']:6.1f}, Primes={r['mean_primes_per_wave']:5.1f} (min={r['min_primes_per_wave']:3d}) | "
            f"TRUE E2/Rz={r['true_e2_over_rz_mean']:+.4f} (max={r['true_e2_over_rz_max']:+.4f}) | CombExc/Rz={r['comb_excess_per_rz_mean']:+.4f}"
        )

    (args.out_dir / "v06_dual_gear_record_gaps.json").write_text(json.dumps(p1_rows, indent=2), encoding="utf-8")
    (args.out_dir / "v06_dual_gear_scale_escape.json").write_text(json.dumps(p2_rows, indent=2), encoding="utf-8")
    (args.out_dir / "v06_fixed_complete_wave_parseval.json").write_text(json.dumps(p3_rows, indent=2), encoding="utf-8")

    for fname, data in [
        ("v06_dual_gear_record_gaps.csv", p1_rows),
        ("v06_dual_gear_scale_escape.csv", p2_rows),
        ("v06_fixed_complete_wave_parseval.csv", p3_rows),
    ]:
        with (args.out_dir / fname).open("w", newline="", encoding="utf-8") as fh:
            writer = csv.DictWriter(fh, fieldnames=list(data[0].keys()))
            writer.writeheader()
            writer.writerows(data)

    print(f"\nCOMPLETE in {round(time.perf_counter() - t0, 2)}s -> Saved v06_* JSON/CSV logs to {args.out_dir}/")


if __name__ == "__main__":
    main()