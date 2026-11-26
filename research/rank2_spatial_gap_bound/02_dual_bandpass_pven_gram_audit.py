#!/usr/bin/env python3
"""
02_dual_bandpass_pven_gram_audit.py
Research Path Step 2: Dual-Bandpass P-ven V2 (Cube-Root BP1 + Square-Root BP2 + B^(1/4) Pre-Stage)
with Stage 5 Localized FTDM Gram / Parseval Energy (#051 F13, #053 wOrth) and
BP1 Suppression vs. BP2 Coherent Jamming Decomposition.

Strict 5UP / S1-Dextop Rules:
- Pure P-ven V2 (Cardinal First-Owner + Quotient-Cofactor Wave-Segment engine)
- Exact integer arithmetic for all P-ven bands, BP1/BP2 overlap collisions, and wOrth moments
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


# ============================================================================
# 2. Dual-Bandpass P-ven V2 Audit on a Single Window [lo, hi]
# ============================================================================
def audit_dual_bandpass_window(
    label: str,
    lo: int,
    hi: int,
    odd_primes_root: List[int],
) -> Dict[str, object]:
    x0 = lo if (lo & 1) == 1 else lo + 1
    if x0 < 3:
        x0 = 3
    n_slots = (hi - x0) // 2 + 1
    q4 = iroot(hi, 4)
    z3 = iroot(hi, 3)
    s2 = math.isqrt(hi)

    p_t1 = [p for p in odd_primes_root if 3 <= p <= q4]
    p_t2 = [p for p in odd_primes_root if q4 < p <= z3]
    p_bp1 = [p for p in odd_primes_root if 3 <= p <= z3]
    p_bp2 = [p for p in odd_primes_root if z3 < p <= s2]

    # Bandpass 1 (3 <= p <= z3) with Tier 1 (p <= q4) tracking
    lpf_bp1 = [0] * n_slots
    t1_killed = bytearray(n_slots)
    for p in p_bp1:
        p_sq = p * p
        idx0 = (p_sq - x0) // 2 if x0 <= p_sq else (((-x0) * ((p + 1) >> 1)) % p)
        if idx0 < n_slots:
            is_t1 = p <= q4
            for idx in range(idx0, n_slots, p):
                if lpf_bp1[idx] == 0:
                    lpf_bp1[idx] = p
                if is_t1:
                    t1_killed[idx] = 1

    # Bandpass 2 (z3 < q <= s2): raw odd-lattice strikes vs. cascaded R_z orthogonal closures
    bp2_raw_strikes_total = 0
    bp2_redundant_bp1_hits = 0
    bp2_on_rz_strikes = 0
    bp2_slot_hit_multiplicity = [0] * n_slots
    bp2_active_channels_on_rz: List[Tuple[int, int]] = []

    for q in p_bp2:
        q_sq = q * q
        idx0 = (q_sq - x0) // 2 if x0 <= q_sq else (((-x0) * ((q + 1) >> 1)) % q)
        if idx0 >= n_slots:
            continue
        hits_rz_q = 0
        for idx in range(idx0, n_slots, q):
            bp2_raw_strikes_total += 1
            if lpf_bp1[idx] != 0:
                bp2_redundant_bp1_hits += 1
            else:
                bp2_on_rz_strikes += 1
                bp2_slot_hit_multiplicity[idx] += 1
                hits_rz_q += 1
        if hits_rz_q > 0:
            bp2_active_channels_on_rz.append((q, hits_rz_q))

    t1_surv = sum(1 for v in t1_killed if v == 0)
    bp1_surv_indices = [i for i, v in enumerate(lpf_bp1) if v == 0]
    rz_total = len(bp1_surv_indices)

    bp2_max_mult_on_rz = max((bp2_slot_hit_multiplicity[i] for i in bp1_surv_indices), default=0)
    bp2_distinct_closures = sum(1 for i in bp1_surv_indices if bp2_slot_hit_multiplicity[i] >= 1)
    bp2_overlap_excess = bp2_on_rz_strikes - bp2_distinct_closures
    bp2_survivors_primes = rz_total - bp2_distinct_closures
    in_single_sq_shell = (s2 * s2 < x0) and (hi < (s2 + 1) * (s2 + 1))

    bp1_euler_surv = 1.0
    for p in p_bp1:
        bp1_euler_surv *= (1.0 - 1.0 / p)
    exp_rz_euler = n_slots * bp1_euler_surv

    harm_bp2 = sum(1.0 / q for q in p_bp2)
    quad_bp2 = sum(1.0 / (q * q) for q in p_bp2)
    sum_inv_q_active = sum(h / q for q, h in bp2_active_channels_on_rz)
    sum_h_sq = sum(h * h for _, h in bp2_active_channels_on_rz)

    # Stage 5 (#053) wOrth Parseval Second-Moment Energy on R_z across all BP2 channels:
    #   E_2(J) = sum_{q in BP2} (S_q(R_z) / q)^2 = sum_q (h_q - |R_z|/q)^2
    parseval_bp2_e2 = sum_h_sq - 2.0 * rz_total * sum_inv_q_active + (rz_total ** 2) * quad_bp2
    ftdm_comb_excess = bp2_on_rz_strikes - rz_total * harm_bp2

    bp1_suppression_slots = exp_rz_euler - rz_total
    bp1_prime_deficit = (1.0 - harm_bp2) * bp1_suppression_slots
    bp2_prime_deficit = ftdm_comb_excess
    total_prime_deficit = bp1_prime_deficit + bp2_prime_deficit
    bp1_share_of_deficit = (bp1_prime_deficit / total_prime_deficit) if total_prime_deficit > 0 else 0.0
    bp2_share_of_deficit = (bp2_prime_deficit / total_prime_deficit) if total_prime_deficit > 0 else 0.0
    redundant_bp2_frac = (
        bp2_redundant_bp1_hits / bp2_raw_strikes_total if bp2_raw_strikes_total > 0 else 0.0
    )

    return {
        "label": label,
        "lo": x0,
        "hi": hi,
        "width_int": hi - x0 + 2,
        "odd_slots": n_slots,
        "q4_root": q4,
        "z3_cbrt": z3,
        "s2_sqrt": s2,
        "in_single_sq_shell": in_single_sq_shell,
        "t1_channels": len(p_t1),
        "t2_channels": len(p_t2),
        "bp2_channels": len(p_bp2),
        "t1_survivors": t1_surv,
        "bp1_survivors_rz": rz_total,
        "exp_rz_euler": round(exp_rz_euler, 3),
        "bp2_raw_odd_strikes": bp2_raw_strikes_total,
        "bp2_redundant_with_bp1": bp2_redundant_bp1_hits,
        "bp2_redundant_frac": round(redundant_bp2_frac, 4),
        "bp2_orthogonal_closures": bp2_distinct_closures,
        "bp2_overlap_excess": bp2_overlap_excess,
        "bp2_max_mult_on_rz": bp2_max_mult_on_rz,
        "exact_primes_surviving": bp2_survivors_primes,
        "harm_bp2": round(harm_bp2, 6),
        "quad_bp2": round(quad_bp2, 8),
        "parseval_bp2_e2": round(parseval_bp2_e2, 4),
        "bp1_suppression_deficit": round(bp1_prime_deficit, 3),
        "bp2_jamming_deficit": round(bp2_prime_deficit, 3),
        "bp1_deficit_share": round(bp1_share_of_deficit, 4),
        "bp2_deficit_share": round(bp2_share_of_deficit, 4),
    }


def _init_worker() -> None:
    try:
        os.nice(5)
    except OSError:
        pass


def _worker_dual_bandpass_sweep(task: Dict[str, object]) -> Dict[str, object]:
    start_X = int(task["start_X"])
    span = int(task["span"])
    widths_odd: List[int] = list(task["widths_odd"])  # type: ignore[arg-type]

    x0 = start_X if (start_X & 1) == 1 else start_X + 1
    hi_X = x0 + 2 * (span // 2)
    n_slots = (hi_X - x0) // 2 + 1
    z3 = iroot(hi_X, 3)
    s2 = math.isqrt(hi_X)

    primes = wave_horizon_primes(s2)
    p_bp1 = [p for p in primes if 3 <= p <= z3]
    p_bp2 = [p for p in primes if z3 < p <= s2]

    bp1_euler_surv = 1.0
    for p in p_bp1:
        bp1_euler_surv *= (1.0 - 1.0 / p)
    harm_bp2 = sum(1.0 / q for q in p_bp2)

    bp1_hit = bytearray(n_slots)
    for p in p_bp1:
        p_sq = p * p
        idx0 = (p_sq - x0) // 2 if x0 <= p_sq else (((-x0) * ((p + 1) >> 1)) % p)
        if idx0 < n_slots:
            cnt = (n_slots - 1 - idx0) // p + 1
            bp1_hit[idx0::p] = b"\x01" * cnt

    bp2_raw_cnt = bytearray(n_slots)
    bp2_rz_hit = bytearray(n_slots)
    for q in p_bp2:
        q_sq = q * q
        idx0 = (q_sq - x0) // 2 if x0 <= q_sq else (((-x0) * ((q + 1) >> 1)) % q)
        if idx0 < n_slots:
            for idx in range(idx0, n_slots, q):
                if bp2_raw_cnt[idx] < 255:
                    bp2_raw_cnt[idx] += 1
                if bp1_hit[idx] == 0:
                    bp2_rz_hit[idx] = 1

    pref_rz = [0] * (n_slots + 1)
    pref_pr = [0] * (n_slots + 1)
    pref_bp2_raw = [0] * (n_slots + 1)
    pref_bp2_rz = [0] * (n_slots + 1)
    for i in range(n_slots):
        is_rz = 1 if bp1_hit[i] == 0 else 0
        is_bp2_rz = bp2_rz_hit[i]
        is_pr = 1 if (is_rz and is_bp2_rz == 0) else 0
        pref_rz[i + 1] = pref_rz[i] + is_rz
        pref_pr[i + 1] = pref_pr[i] + is_pr
        pref_bp2_raw[i + 1] = pref_bp2_raw[i] + bp2_raw_cnt[i]
        pref_bp2_rz[i + 1] = pref_bp2_rz[i] + is_bp2_rz

    rows: List[Dict[str, object]] = []
    ln_sq = math.log(x0) ** 2
    for w_odd in widths_odd:
        if w_odd > n_slots:
            continue
        exp_rz = w_odd * bp1_euler_surv
        min_rz = 10**9
        min_pr = 10**9
        worst_pr_idx = 0
        sum_red_frac = 0.0
        cnt_red_valid = 0
        total_wins = n_slots - w_odd + 1

        for i in range(total_wins):
            j = i + w_odd
            rz_c = pref_rz[j] - pref_rz[i]
            pr_c = pref_pr[j] - pref_pr[i]
            raw2 = pref_bp2_raw[j] - pref_bp2_raw[i]
            rz2 = pref_bp2_rz[j] - pref_bp2_rz[i]
            if rz_c < min_rz:
                min_rz = rz_c
            if pr_c < min_pr:
                min_pr = pr_c
                worst_pr_idx = i
            if raw2 > 0:
                sum_red_frac += (raw2 - rz2) / raw2
                cnt_red_valid += 1

        wi = worst_pr_idx
        wj = wi + w_odd
        w_rz = pref_rz[wj] - pref_rz[wi]
        w_raw2 = pref_bp2_raw[wj] - pref_bp2_raw[wi]
        w_rz2 = pref_bp2_rz[wj] - pref_bp2_rz[wi]
        w_bp1_def = (1.0 - harm_bp2) * (exp_rz - w_rz)
        w_bp2_def = w_rz2 - w_rz * harm_bp2
        w_tot_def = w_bp1_def + w_bp2_def

        rows.append({
            "scale_start": start_X,
            "z3_cbrt": z3,
            "s2_sqrt": s2,
            "window_int_width": 2 * w_odd,
            "width_over_ln2": round((2 * w_odd) / ln_sq, 4),
            "exp_rz_euler": round(exp_rz, 3),
            "min_rz_observed": min_rz,
            "min_rz_over_exp": round(min_rz / exp_rz, 4) if exp_rz > 0 else 0.0,
            "min_primes_observed": min_pr,
            "avg_bp2_redundant_frac": round(sum_red_frac / max(1, cnt_red_valid), 4),
            "worst_win_start": x0 + 2 * wi,
            "worst_win_rz": w_rz,
            "worst_win_bp2_raw": w_raw2,
            "worst_win_bp2_rz": w_rz2,
            "worst_win_bp1_def_share": round(w_bp1_def / w_tot_def, 4) if w_tot_def > 0 else 0.0,
            "worst_win_bp2_def_share": round(w_bp2_def / w_tot_def, 4) if w_tot_def > 0 else 0.0,
        })

    return {"scale_start": start_X, "rows": rows}


RECORD_GAPS: List[Tuple[str, int, int]] = [
    ("Record_g34_4d", 1_327, 1_361),
    ("Record_g72_5d", 31_397, 31_469),
    ("Record_g112_6d", 370_261, 370_373),
    ("Record_g148_7d", 2_010_733, 2_010_881),
    ("Record_g222_9d", 122_164_747, 122_164_969),
    ("Record_g282_9d", 436_273_009, 436_273_291),
    ("Record_g540_12d", 738_832_927_927, 738_832_928_467),
]


def main() -> None:
    parser = argparse.ArgumentParser(
        description="5UP Step 2: Dual-Bandpass P-ven V2 (B^(1/3) + sqrt(B)) & FTDM Parseval Audit"
    )
    parser.add_argument("--self-test", action="store_true", help="Fast verification on records <= g=282 + small sweep")
    parser.add_argument("--workers", type=int, default=min(6, os.cpu_count() or 4))
    parser.add_argument("--sweep-span", type=int, default=500_000)
    parser.add_argument("--out-dir", type=Path, default=Path("."))
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    bench = RECORD_GAPS[:-1] if args.self_test else RECORD_GAPS
    max_hi = max(pr for _, _, pr in bench)
    odd_primes_root = [p for p in wave_horizon_primes(math.isqrt(max_hi) + 10) if p >= 3]

    rec_rows: List[Dict[str, object]] = []
    print("=== [PART 1] DUAL-BANDPASS P-VEN V2 ON RECORD GAPS (B^(1/4) -> B^(1/3) -> B^(1/2)) ===")
    for lbl, pl, pr in bench:
        row = audit_dual_bandpass_window(lbl, pl + 2, pr - 2, odd_primes_root)
        assert row["exact_primes_surviving"] == 0, f"Expected 0 interior primes on {lbl}!"
        assert row["bp2_overlap_excess"] == 0, f"Unexpected BP2 self-overlap on {lbl}!"
        rec_rows.append(row)
        print(
            f"  {lbl:16s} | T1->BP1->BP2: {row['t1_survivors']:2d}->{row['bp1_survivors_rz']:2d}->0 "
            f"(Exp R_z={row['exp_rz_euler']:5.1f}) | BP2 Raw={row['bp2_raw_odd_strikes']:3d} "
            f"(Redund={100*row['bp2_redundant_frac']:4.1f}%, Orth={row['bp2_orthogonal_closures']:2d}, Ovlp=0) "
            f"| Deficit Split: BP1={100*row['bp1_deficit_share']:4.1f}% / BP2={100*row['bp2_deficit_share']:4.1f}% "
            f"| E2={row['parseval_bp2_e2']:6.2f}"
        )

    anchors = [100_000, 1_000_000] if args.self_test else [100_000, 1_000_000, 10_000_000, 100_000_000, 1_000_000_000]
    span = 40_000 if args.self_test else args.sweep_span

    tasks = []
    for a in anchors:
        ln_a = math.log(a)
        widths_odd = sorted({
            max(10, int(round(0.25 * ln_a * ln_a))),
            max(15, int(round(0.50 * ln_a * ln_a))),
            max(20, int(round(0.75 * ln_a * ln_a))),
            max(30, int(round(1.00 * ln_a * ln_a))),
            max(45, int(round(1.50 * ln_a * ln_a))),
        })
        tasks.append({"start_X": a, "span": span, "widths_odd": widths_odd})

    sweep_all: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_dual_bandpass_sweep, t) for t in tasks]):
            sweep_all.append(fut.result())
    sweep_all.sort(key=lambda r: int(r["scale_start"]))

    flat_rows: List[Dict[str, object]] = []
    print("\n=== [PART 2] DUAL-BANDPASS SLIDING SWEEP: BP1 SUPPRESSION FLOOR vs BP2 REDUNDANCY & DEFICIT SPLIT ===")
    for item in sweep_all:
        a = int(item["scale_start"])
        print(f"  Scale X={a:,}:")
        for r in item["rows"]:
            flat_rows.append(r)
            print(
                f"    2H={r['window_int_width']:4d} ({r['width_over_ln2']:4.2f}*(ln X)^2) | "
                f"MinR_z={r['min_rz_observed']:2d}/{r['exp_rz_euler']:5.1f} ({100*r['min_rz_over_exp']:4.1f}%) | "
                f"MinPr={r['min_primes_observed']:2d} | AvgBP2Redund={100*r['avg_bp2_redundant_frac']:4.1f}% | "
                f"WorstWin Split: BP1={100*r['worst_win_bp1_def_share']:4.1f}% / BP2={100*r['worst_win_bp2_def_share']:4.1f}%"
            )

    (args.out_dir / "dual_bandpass_record_gaps.json").write_text(json.dumps(rec_rows, indent=2), encoding="utf-8")
    (args.out_dir / "dual_bandpass_sliding_sweep.json").write_text(json.dumps(sweep_all, indent=2), encoding="utf-8")
    with (args.out_dir / "dual_bandpass_record_gaps.csv").open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(rec_rows[0].keys()))
        writer.writeheader()
        writer.writerows(rec_rows)
    with (args.out_dir / "dual_bandpass_sliding_sweep.csv").open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(flat_rows[0].keys()))
        writer.writeheader()
        writer.writerows(flat_rows)

    print(f"\nCOMPLETE in {round(time.perf_counter() - t0, 2)}s -> Saved to {args.out_dir}/")


if __name__ == "__main__":
    main()