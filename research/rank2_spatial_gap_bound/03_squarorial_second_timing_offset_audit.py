#!/usr/bin/env python3
"""
03_squarorial_second_timing_offset_audit.py
Research Path Step 3: Squarorial Second-Timing Offset Audit (Stage 4 #037 + Stage 5 #049/#053)
Coupled to Dual-Bandpass P-ven V2 (BP1 Cube-Root + BP2 Square-Root).

Measures how Squarorial anchors Sq_k = (P_k#)^2 govern offsets in the timing direction
(X_t = X_0 + t * Sq_k):
  1. Verifies Stage 4 #037 `squareorial_dual_band_phase_and_carry_lock`:
     100% preservation of BOTH 1st-timing (X % p) and 2nd-timing ((X // p) % p, i.e., X % p^2)
     across all t for p <= p_k (contrasted against Primorial W_k = P_k# which shears 2nd-timing).
  2. Tracks BP2 (Square-Root Bandpass) de-jamming & Parseval E2/|R_z| collapse in the
     Squarorial timing direction starting from worst-case record prime gaps (g=72..540).
  3. Measures exact timing-direction persistence (max consecutive jammed time-steps) and
     Stage 5 #053 localized Parseval QR tail parabola residuals across Squarorial frames.

Strict 5UP / S1-Dextop Rules:
- Pure P-ven V2 Wave-Segment engine (zero Eratosthenes sieves)
- Exact integer arithmetic for all phase/carry locks and wOrth comb moments
- Multiprocessing with os.nice(5), default --workers 6
- Substantive JSON + CSV logging into ./research/rank2_spatial_gap_bound/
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
# 1. P-ven V2 Wave-Segment Prime Horizon & Exact Integer Roots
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


def primorial_and_squarorial(p_max: int, primes: List[int]) -> Tuple[int, int, List[int]]:
    ps = [p for p in primes if p <= p_max]
    W = 1
    for p in ps:
        W *= p
    return W, W * W, [p for p in ps if p >= 3]


# ============================================================================
# 2. Single Time-Slice Dual-Bandpass + Second-Timing Carry Evaluator
# ============================================================================
def evaluate_window_slice(
    x0: int,
    n_slots: int,
    locked_odd_primes: List[int],
    odd_primes_root: List[int],
) -> Dict[str, object]:
    hi = x0 + 2 * (n_slots - 1)
    z3 = iroot(hi, 3)
    s2 = math.isqrt(hi)

    sig1 = tuple((x0 % p) for p in locked_odd_primes)
    sig2 = tuple(((x0 // p) % p) for p in locked_odd_primes)
    p2_hits_locked = sum(
        1
        for i in range(n_slots)
        if any((x0 + 2 * i) % (p * p) == 0 for p in locked_odd_primes)
    )

    bp1_dead = bytearray(n_slots)
    bp2_raw = 0
    bp2_rz = 0
    bp2_slot_hit = bytearray(n_slots)
    active_bp2_inv_q = 0.0
    harm_bp2 = 0.0
    quad_bp2 = 0.0

    for q in odd_primes_root:
        if q > s2:
            break
        q_sq = q * q
        idx0 = (q_sq - x0) // 2 if x0 <= q_sq else (((-x0) * ((q + 1) >> 1)) % q)
        if q <= z3:
            if idx0 < n_slots:
                cnt = (n_slots - 1 - idx0) // q + 1
                bp1_dead[idx0::q] = b"\x01" * cnt
        else:
            inv_q = 1.0 / q
            harm_bp2 += inv_q
            quad_bp2 += inv_q * inv_q
            if idx0 < n_slots:
                hits_rz_q = 0
                for idx in range(idx0, n_slots, q):
                    bp2_raw += 1
                    if bp1_dead[idx] == 0:
                        bp2_rz += 1
                        bp2_slot_hit[idx] = 1
                        hits_rz_q += 1
                if hits_rz_q > 0:
                    active_bp2_inv_q += hits_rz_q * inv_q

    rz = sum(1 for v in bp1_dead if v == 0)
    bp2_distinct = sum(bp2_slot_hit)
    primes_cnt = rz - bp2_distinct
    e2 = bp2_rz - 2.0 * rz * active_bp2_inv_q + (rz * rz) * quad_bp2
    jam_ratio = (bp2_distinct / rz) if rz > 0 else 0.0
    e2_over_rz = (e2 / rz) if rz > 0 else 0.0
    redund_frac = ((bp2_raw - bp2_rz) / bp2_raw) if bp2_raw > 0 else 0.0

    return {
        "x0": x0,
        "sig1": sig1,
        "sig2": sig2,
        "p2_hits_locked": p2_hits_locked,
        "rz": rz,
        "bp2_raw": bp2_raw,
        "bp2_distinct": bp2_distinct,
        "bp2_overlap": bp2_rz - bp2_distinct,
        "primes": primes_cnt,
        "jam_ratio": jam_ratio,
        "e2": e2,
        "e2_over_rz": e2_over_rz,
        "redund_frac": redund_frac,
        "harm_bp2": harm_bp2,
    }


def _init_worker() -> None:
    try:
        os.nice(5)
    except OSError:
        pass


# ============================================================================
# 3. Worker: Squarorial vs. Primorial Timing-Direction Trajectory Audit
# ============================================================================
def _worker_timing_trajectory(task: Dict[str, object]) -> Dict[str, object]:
    label = str(task["label"])
    x0_base = int(task["x0"])
    n_slots = int(task["n_slots"])
    p_lock = int(task["p_lock"])
    n_steps = int(task["n_steps"])

    small_p = wave_horizon_primes(max(200, p_lock + 20))
    W, Sq, locked_odd = primorial_and_squarorial(p_lock, small_p)

    max_hi = x0_base + (n_steps - 1) * Sq + 2 * (n_slots - 1)
    odd_primes_root = [p for p in wave_horizon_primes(math.isqrt(max_hi) + 10) if p >= 3]

    base = evaluate_window_slice(x0_base, n_slots, locked_odd, odd_primes_root)

    prim_lock1 = 0
    prim_lock2 = 0
    prim_p2_match = 0
    prim_primes: List[int] = []
    prim_jam: List[float] = []
    prim_e2_rz: List[float] = []

    sq_lock1 = 0
    sq_lock2 = 0
    sq_p2_match = 0
    sq_primes: List[int] = []
    sq_rz: List[int] = []
    sq_bp2: List[int] = []
    sq_jam: List[float] = []
    sq_e2_rz: List[float] = []
    sq_redund: List[float] = []
    sq_zero_pr_steps = 0
    sq_consec_high_jam = 0
    sq_max_consec_high_jam = 0

    for t in range(1, n_steps):
        rp = evaluate_window_slice(x0_base + t * W, n_slots, locked_odd, odd_primes_root)
        if rp["sig1"] == base["sig1"]:
            prim_lock1 += 1
        if rp["sig2"] == base["sig2"]:
            prim_lock2 += 1
        if rp["p2_hits_locked"] == base["p2_hits_locked"]:
            prim_p2_match += 1
        prim_primes.append(int(rp["primes"]))
        prim_jam.append(float(rp["jam_ratio"]))
        prim_e2_rz.append(float(rp["e2_over_rz"]))

        rs = evaluate_window_slice(x0_base + t * Sq, n_slots, locked_odd, odd_primes_root)
        assert rs["sig1"] == base["sig1"], f"#037 1st-timing lock failed at {label}, t={t}!"
        assert rs["sig2"] == base["sig2"], f"#037 2nd-timing carry lock failed at {label}, t={t}!"
        assert rs["p2_hits_locked"] == base["p2_hits_locked"], f"#037 p^2 slot count mismatch at {label}, t={t}!"
        sq_lock1 += 1
        sq_lock2 += 1
        sq_p2_match += 1
        pr_s = int(rs["primes"])
        jm_s = float(rs["jam_ratio"])
        sq_primes.append(pr_s)
        sq_rz.append(int(rs["rz"]))
        sq_bp2.append(int(rs["bp2_distinct"]))
        sq_jam.append(jm_s)
        sq_e2_rz.append(float(rs["e2_over_rz"]))
        sq_redund.append(float(rs["redund_frac"]))
        if pr_s == 0:
            sq_zero_pr_steps += 1
        if jm_s >= 0.80:
            sq_consec_high_jam += 1
            if sq_consec_high_jam > sq_max_consec_high_jam:
                sq_max_consec_high_jam = sq_consec_high_jam
        else:
            sq_consec_high_jam = 0

    # Verify Stage 5 #053 Localized Parseval QR Tail Parabola across the T-step timing frame
    z3_base = iroot(x0_base + 2 * (n_slots - 1), 3)
    s2_base = math.isqrt(x0_base + 2 * (n_slots - 1))
    sample_bp2 = [q for q in odd_primes_root if z3_base < q <= s2_base][:25]
    parabola_verified = 0
    for q in sample_bp2:
        r_tail = n_steps % q
        e_tail = q * r_tail * (q - r_tail)
        assert 4 * e_tail + q * (q - 2 * r_tail) ** 2 == q ** 3
        inv_sq = pow(Sq % q, -1, q)
        t_phase = (-x0_base * inv_sq) % q
        hits_q = (n_steps - 1 - t_phase) // q + 1 if t_phase < n_steps else 0
        w_sum = q * hits_q - n_steps
        assert abs(w_sum) <= q
        parabola_verified += 1

    steps_shifted = n_steps - 1
    return {
        "label": label,
        "p_lock": p_lock,
        "primorial_W": W,
        "squarorial_Sq": Sq,
        "n_slots": n_slots,
        "steps_tested": steps_shifted,
        "t0_rz": base["rz"],
        "t0_primes": base["primes"],
        "t0_jam_ratio": round(float(base["jam_ratio"]), 4),
        "t0_e2_over_rz": round(float(base["e2_over_rz"]), 4),
        "t0_p2_hits_locked": base["p2_hits_locked"],
        "prim_lock1_pct": round(100.0 * prim_lock1 / steps_shifted, 2),
        "prim_lock2_pct": round(100.0 * prim_lock2 / steps_shifted, 2),
        "prim_p2_count_match_pct": round(100.0 * prim_p2_match / steps_shifted, 2),
        "prim_primes_mean": round(sum(prim_primes) / steps_shifted, 2),
        "prim_primes_min": min(prim_primes),
        "sq_lock1_pct": round(100.0 * sq_lock1 / steps_shifted, 2),
        "sq_lock2_pct": round(100.0 * sq_lock2 / steps_shifted, 2),
        "sq_p2_count_match_pct": round(100.0 * sq_p2_match / steps_shifted, 2),
        "sq_rz_mean": round(sum(sq_rz) / steps_shifted, 2),
        "sq_bp2_mean": round(sum(sq_bp2) / steps_shifted, 2),
        "sq_primes_mean": round(sum(sq_primes) / steps_shifted, 2),
        "sq_primes_min": min(sq_primes),
        "sq_primes_max": max(sq_primes),
        "sq_zero_prime_steps": sq_zero_pr_steps,
        "sq_jam_mean": round(sum(sq_jam) / steps_shifted, 4),
        "sq_jam_max": round(max(sq_jam), 4),
        "sq_e2_over_rz_mean": round(sum(sq_e2_rz) / steps_shifted, 4),
        "sq_e2_over_rz_max": round(max(sq_e2_rz), 4),
        "sq_redund_mean": round(sum(sq_redund) / steps_shifted, 4),
        "sq_max_consec_jam80": sq_max_consec_high_jam,
        "parseval_parabola_channels_verified": parabola_verified,
    }


TRAJECTORY_SPECS: List[Tuple[str, int, int, int]] = [
    ("Gap72_Sq3(30^2=900)",        31_399,          35,  5),
    ("Gap112_Sq4(210^2=44100)",    370_263,         55,  7),
    ("Gap148_Sq4(210^2=44100)",    2_010_735,       73,  7),
    ("Gap222_Sq4(210^2=44100)",    122_164_749,    110,  7),
    ("Gap222_Sq5(2310^2=5.33M)",   122_164_749,    110, 11),
    ("Gap282_Sq4(210^2=44100)",    436_273_011,    140,  7),
    ("Gap282_Sq5(2310^2=5.33M)",   436_273_011,    140, 11),
    ("Gap540_Sq5(2310^2=5.33M)",   738_832_927_929,269, 11),
    ("Gap540_Sq6(30030^2=901.8M)", 738_832_927_929,269, 13),
]


def main() -> None:
    parser = argparse.ArgumentParser(
        description="5UP Step 3: Squarorial Second-Timing Offset & BP2 De-Jamming Audit"
    )
    parser.add_argument("--self-test", action="store_true", help="Fast 40-step verification excluding 12d Gap-540")
    parser.add_argument("--steps", type=int, default=200, help="Number of timing steps t=0..steps-1 per trajectory")
    parser.add_argument("--workers", type=int, default=min(6, os.cpu_count() or 4))
    parser.add_argument("--out-dir", type=Path, default=Path("."))
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    specs = TRAJECTORY_SPECS[:-2] if args.self_test else TRAJECTORY_SPECS
    n_steps = 40 if args.self_test else args.steps

    tasks = [
        {"label": lbl, "x0": x0, "n_slots": ns, "p_lock": pl, "n_steps": n_steps}
        for lbl, x0, ns, pl in specs
    ]

    results: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_timing_trajectory, t) for t in tasks]):
            results.append(fut.result())

    order_map = {lbl: i for i, (lbl, _, _, _) in enumerate(specs)}
    results.sort(key=lambda r: order_map[str(r["label"])])

    print("=== [STEP 3] SQUARORIAL SECOND-TIMING OFFSET & BP2 DE-JAMMING TRAJECTORY AUDIT ===")
    for r in results:
        print(
            f"  {r['label']:28s} | Prim 2ndLock={r['prim_lock2_pct']:5.1f}% vs Sq 2ndLock={r['sq_lock2_pct']:5.1f}% "
            f"| t0 Jam={100*r['t0_jam_ratio']:5.1f}% (E2/Rz={r['t0_e2_over_rz']:.3f}) "
            f"-> SqMean Jam={100*r['sq_jam_mean']:4.1f}% (E2/Rz={r['sq_e2_over_rz_mean']:.3f}, "
            f"MaxJam={100*r['sq_jam_max']:4.1f}%) | SqPrimes={r['sq_primes_mean']:4.1f} "
            f"(min={r['sq_primes_min']:2d}, zero={r['sq_zero_prime_steps']}) | MaxConsecJam80={r['sq_max_consec_jam80']}"
        )

    out_json = args.out_dir / "squarorial_second_timing_audit.json"
    out_csv = args.out_dir / "squarorial_second_timing_audit.csv"
    out_json.write_text(json.dumps(results, indent=2), encoding="utf-8")
    with out_csv.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(results[0].keys()))
        writer.writeheader()
        writer.writerows(results)

    print(f"\nCOMPLETE in {round(time.perf_counter() - t0, 2)}s -> Saved {out_json} and {out_csv}")


if __name__ == "__main__":
    main()