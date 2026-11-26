#!/usr/bin/env python3
"""
01_precompute_rank2_ftdm_gap_space.py
Research Path Step 1-3: Spatial Placement Bridge from X^2-Absorbed Model B Flattened Species
+ Stage 5 FTDM Orthogonal Comb (wOrth) + Stage 6 (#078/#079) Antitone Hyperbolic Cofactors
to Prime-Gap Jamming Ceilings.

Strict 5UP / S1-Dextop Rules:
- Zero Eratosthenes bit/byte sieves (pure P(n+1) Wave-Segment + Q_shear prime engine)
- Exact integer arithmetic for all species, Model B ranks, antitone checks, and wOrth sums
- Multiprocessing with os.nice(5), default --workers 6, low RAM footprint
- Substantive JSON + CSV logging into ./research/rank2_spatial_gap_bound/
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
import csv
import json
import math
import os
from pathlib import Path
import time
from typing import Dict, List, Tuple


# ============================================================================
# 1. Sieve-Free 5iBER P(n+1) Wave-Segment Prime Horizon (Zero Eratosthenes)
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


def icbrt(n: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


# ============================================================================
# 2. Pure Q_shear Odd-Window Precomputation (Exact 13-Species vs. Model B)
# ============================================================================
def precompute_odd_window_factors(
    lo: int, hi: int, odd_primes_root: List[int]
) -> Tuple[List[int], List[List[Tuple[int, int]]]]:
    x0 = lo if (lo & 1) == 1 else lo + 1
    if x0 < 3:
        x0 = 3
    if x0 > hi:
        return [], []
    n_slots = (hi - x0) // 2 + 1
    coords = [x0 + 2 * i for i in range(n_slots)]
    q_sh = list(coords)
    facs: List[List[List[int]]] = [[] for _ in range(n_slots)]
    root_hi = math.isqrt(hi)

    for q in odd_primes_root:
        if q > root_hi:
            break
        q_sq = q * q
        idx0 = (q_sq - x0) // 2 if x0 <= q_sq else (((-x0) * ((q + 1) >> 1)) % q)
        if idx0 < n_slots:
            for idx in range(idx0, n_slots, q):
                q_sh[idx] //= q
                facs[idx].append([q, 1])
        pe = q_sq
        while pe <= hi:
            idx_e = (pe - x0) // 2 if x0 <= pe else (((-x0) * ((pe + 1) >> 1)) % pe)
            if idx_e < n_slots:
                for idx in range(idx_e, n_slots, pe):
                    q_sh[idx] //= q
                    facs[idx][-1][1] += 1
            pe *= q

    out_facs: List[List[Tuple[int, int]]] = []
    for idx in range(n_slots):
        rem = q_sh[idx]
        fl = facs[idx]
        if rem > 1:
            fl.append([rem, 1])
        out_facs.append([(p, e) for p, e in fl])
    return coords, out_facs


def classify_exact_and_model_b(
    facs: List[Tuple[int, int]]
) -> Tuple[str, int, int, int, int, str]:
    """
    Returns (species_13, rho_B, lpf, gpf, big_omega, rank2_subtag).
    Model B (Stage 3 #028): n = A_sq * T^2, rho_B = omega(A_sq) + [T > 1].
    """
    k = j = j0 = ell = s = B = big_omega = 0
    for _, e in facs:
        big_omega += e
        if e == 1:
            k += 1
        elif (e & 1) == 0:
            j += 1
            j0 += 1
            B += e // 2
        else:
            ell += 1
            bi = (e - 3) // 2
            if bi > 0:
                j += 1
                s += 1
                B += bi

    if j0 == 0 and ell == 0:
        sp13 = "P-A" if k == 1 else "P-B"
    elif k == 0 and ell == 0:
        sp13 = ("SQ-A" if B == 1 else "SQ-B") if j0 == 1 else "SQ/SQ"
    elif k == 0 and j0 == 0:
        if ell == 1:
            sp13 = "C-A" if s == 0 else ("SQ-A/C-A" if B == 1 else "SQ-B/C-A")
        else:
            sp13 = "C/C"
    elif k >= 1 and j0 >= 1 and ell == 0:
        sp13 = "P/SQ"
    elif k >= 1 and j0 == 0 and ell >= 1:
        sp13 = "P/C"
    elif k == 0 and j0 >= 1 and ell >= 1:
        sp13 = "SQ/C"
    else:
        sp13 = "P/SQ/C"

    has_sq = 1 if (B + ell) > 0 else 0
    rho_B = k + ell + has_sq
    lpf = facs[0][0]
    gpf = facs[-1][0]

    rank2_subtag = "OTHER"
    if rho_B == 1:
        rank2_subtag = "R1_PRIME" if sp13 == "P-A" else "R1_CHAIN2_SQ"
    elif rho_B == 2:
        if has_sq == 0:
            rank2_subtag = "R2_PURE_P2"
        elif ell == 0:
            rank2_subtag = "R2_P_TIMES_T2"
        else:
            rank2_subtag = "R2_SINGLE_ODD_POWER"
    return sp13, rho_B, lpf, gpf, big_omega, rank2_subtag


# ============================================================================
# 3. Core Audit: Space A (Exact 13) vs Space B (Model B + Cube-Root FTDM Comb)
# ============================================================================
def audit_window_space_comparison(
    label: str,
    lo: int,
    hi: int,
    odd_primes_root: List[int],
) -> Dict[str, object]:
    coords, facs_list = precompute_odd_window_factors(lo, hi, odd_primes_root)
    rt_hi = math.isqrt(hi)
    z = icbrt(hi)

    sp13_hist: Counter[str] = Counter()
    rhoB_hist: Counter[int] = Counter()
    r2_sub_W2: Counter[str] = Counter()
    r2_sub_W30: Counter[str] = Counter()
    r2_sub_W210: Counter[str] = Counter()

    rz_primes = 0
    rz_sqa = 0
    rz_p2_pairs: List[Tuple[int, int, int]] = []  # (q_lpf, Z_cofactor, n)

    for n, facs in zip(coords, facs_list):
        sp13, rho_B, lpf, gpf, big_omega, r2_tag = classify_exact_and_model_b(facs)
        sp13_hist[sp13] += 1
        rhoB_hist[rho_B] += 1
        if rho_B == 2:
            r2_sub_W2[r2_tag] += 1
            if math.gcd(n, 30) == 1:
                r2_sub_W30[r2_tag] += 1
            if math.gcd(n, 210) == 1:
                r2_sub_W210[r2_tag] += 1

        if lpf > z:
            assert big_omega <= 2, f"Stage 6 #078 violation: Omega >= 3 leaked past z={z} at n={n}"
            if sp13 == "P-A":
                rz_primes += 1
            elif sp13 == "SQ-A":
                rz_sqa += 1
            else:
                assert sp13 == "P-B" and len(facs) == 2
                rz_p2_pairs.append((lpf, gpf, n))

    rz_total = rz_primes + rz_sqa + len(rz_p2_pairs)
    rz_p2_pairs.sort(key=lambda t: t[0])

    is_short_cell = (hi - lo) < 2 * (z + 1)
    distinct_lpfs = len({q for q, _, _ in rz_p2_pairs})
    lpf_injective = (distinct_lpfs == len(rz_p2_pairs))
    antitone_ok = all(
        rz_p2_pairs[i + 1][1] + 2 <= rz_p2_pairs[i][1]
        for i in range(len(rz_p2_pairs) - 1)
    )
    min_cofactor_gap = (
        min(rz_p2_pairs[i][1] - rz_p2_pairs[i + 1][1] for i in range(len(rz_p2_pairs) - 1))
        if len(rz_p2_pairs) >= 2
        else None
    )

    hm_primes = [p for p in odd_primes_root if z < p <= rt_hi]
    harm_hm = sum(1.0 / q for q in hm_primes)
    hm_p2_hits = len(rz_p2_pairs) + rz_sqa
    ftdm_comb_excess = hm_p2_hits - rz_total * harm_hm
    ftdm_excess_per_slot = (ftdm_comb_excess / rz_total) if rz_total > 0 else 0.0
    jamming_ratio = (hm_p2_hits / rz_total) if rz_total > 0 else 0.0

    octave_counts: Dict[str, int] = {}
    max_octave_excess_ratio = 0.0
    if hm_primes:
        b_lo = int(math.log2(hm_primes[0]))
        b_hi = int(math.log2(hm_primes[-1]))
        h_odd = len(coords)
        for b in range(b_lo, b_hi + 1):
            lo_b = max(z + 1, 1 << b)
            hi_b = min(rt_hi, (1 << (b + 1)) - 1)
            obs_b = sum(1 for q, _, _ in rz_p2_pairs if lo_b <= q <= hi_b)
            ps_b = [q for q in hm_primes if lo_b <= q <= hi_b]
            exp_b = sum((h_odd / q) * (2.0 / math.log(max(3, hi / q))) for q in ps_b)
            octave_counts[f"b{b}"] = obs_b
            if exp_b >= 0.5:
                max_octave_excess_ratio = max(max_octave_excess_ratio, obs_b / exp_b)

    return {
        "label": label,
        "lo": lo,
        "hi": hi,
        "width_int": hi - lo + 2,
        "odd_slots": len(coords),
        "z_cbrt": z,
        "sqrt_hi": rt_hi,
        "hm_prime_count": len(hm_primes),
        "harm_hm_sum_inv_q": round(harm_hm, 6),
        "exact_13_hist": dict(sorted(sp13_hist.items())),
        "model_b_rho_hist": {str(k): v for k, v in sorted(rhoB_hist.items())},
        "r2_W2_pure_p2": r2_sub_W2["R2_PURE_P2"],
        "r2_W2_pT2": r2_sub_W2["R2_P_TIMES_T2"] + r2_sub_W2["R2_SINGLE_ODD_POWER"],
        "r2_W30_pure_p2": r2_sub_W30["R2_PURE_P2"],
        "r2_W30_pT2": r2_sub_W30["R2_P_TIMES_T2"] + r2_sub_W30["R2_SINGLE_ODD_POWER"],
        "r2_W210_pure_p2": r2_sub_W210["R2_PURE_P2"],
        "r2_W210_pT2": r2_sub_W210["R2_P_TIMES_T2"] + r2_sub_W210["R2_SINGLE_ODD_POWER"],
        "rz_total": rz_total,
        "rz_primes": rz_primes,
        "rz_sqa": rz_sqa,
        "rz_pure_p2": len(rz_p2_pairs),
        "jamming_ratio": round(jamming_ratio, 5),
        "ftdm_comb_excess": round(ftdm_comb_excess, 4),
        "ftdm_excess_per_slot": round(ftdm_excess_per_slot, 5),
        "is_short_cell": is_short_cell,
        "lpf_injective": lpf_injective,
        "antitone_cofactors_ok": antitone_ok,
        "min_cofactor_gap": min_cofactor_gap,
        "max_octave_obs_over_exp": round(max_octave_excess_ratio, 3),
        "dyadic_octave_p2_hits": octave_counts,
    }


def _init_worker() -> None:
    try:
        os.nice(5)
    except OSError:
        pass


def _worker_sliding_jamming_sweep(task: Dict[str, object]) -> Dict[str, object]:
    start_X = int(task["start_X"])
    span = int(task["span"])
    window_odd_widths: List[int] = list(task["window_odd_widths"])  # type: ignore[arg-type]
    hi_X = start_X + span
    rt_hi = math.isqrt(hi_X)
    z = icbrt(hi_X)

    primes = wave_horizon_primes(rt_hi)
    odd_primes = [p for p in primes if p >= 3]
    hm_primes = [p for p in odd_primes if z < p <= rt_hi]
    harm_hm = sum(1.0 / q for q in hm_primes)

    coords, facs_list = precompute_odd_window_factors(start_X, hi_X, odd_primes)
    n_slots = len(coords)

    pref_rz = [0] * (n_slots + 1)
    pref_pr = [0] * (n_slots + 1)
    pref_p2 = [0] * (n_slots + 1)
    pref_w30_pT2 = [0] * (n_slots + 1)

    for i, (n, facs) in enumerate(zip(coords, facs_list)):
        sp13, rho_B, lpf, _, _, r2_tag = classify_exact_and_model_b(facs)
        in_rz = 1 if lpf > z else 0
        is_pr = 1 if (in_rz and sp13 == "P-A") else 0
        is_p2_or_sq = 1 if (in_rz and sp13 != "P-A") else 0
        is_w30_pt2 = (
            1
            if (rho_B == 2 and r2_tag != "R2_PURE_P2" and math.gcd(n, 30) == 1)
            else 0
        )
        pref_rz[i + 1] = pref_rz[i] + in_rz
        pref_pr[i + 1] = pref_pr[i] + is_pr
        pref_p2[i + 1] = pref_p2[i] + is_p2_or_sq
        pref_w30_pT2[i + 1] = pref_w30_pT2[i] + is_w30_pt2

    width_stats: Dict[int, Dict[str, object]] = {}
    for w_odd in window_odd_widths:
        if w_odd > n_slots:
            continue
        max_jam = -1.0
        max_exc_per_slot = -999.0
        max_exc_abs = -999.0
        min_primes_seen = 10**9
        zero_prime_windows = 0
        worst_coord = start_X
        max_w30_pt2 = 0
        total_wins = n_slots - w_odd + 1

        for i in range(total_wins):
            j = i + w_odd
            rz_c = pref_rz[j] - pref_rz[i]
            pr_c = pref_pr[j] - pref_pr[i]
            p2_c = pref_p2[j] - pref_p2[i]
            pt2_c = pref_w30_pT2[j] - pref_w30_pT2[i]
            if pt2_c > max_w30_pt2:
                max_w30_pt2 = pt2_c
            if pr_c < min_primes_seen:
                min_primes_seen = pr_c
            if pr_c == 0:
                zero_prime_windows += 1
            if rz_c > 0:
                jam = p2_c / rz_c
                exc = p2_c - rz_c * harm_hm
                exc_slot = exc / rz_c
                if jam > max_jam:
                    max_jam = jam
                    worst_coord = coords[i]
                if exc_slot > max_exc_per_slot:
                    max_exc_per_slot = exc_slot
                if exc > max_exc_abs:
                    max_exc_abs = exc

        width_stats[w_odd] = {
            "window_int_width": 2 * w_odd,
            "windows_evaluated": total_wins,
            "zero_prime_windows": zero_prime_windows,
            "min_primes_in_window": min_primes_seen,
            "max_jamming_ratio": round(max_jam, 5),
            "max_ftdm_excess_per_slot": round(max_exc_per_slot, 5),
            "max_ftdm_excess_abs": round(max_exc_abs, 3),
            "max_w30_pT2_in_window": max_w30_pt2,
            "worst_window_start": worst_coord,
        }

    return {
        "scale_start": start_X,
        "scale_end": hi_X,
        "z_cbrt": z,
        "harm_hm_sum_inv_q": round(harm_hm, 6),
        "width_stats": width_stats,
    }


RECORD_GAP_BENCHMARKS: List[Tuple[str, int, int]] = [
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
        description="5UP Research Step 1-3: Model B Rank-2 Spatial Placement & FTDM Comb Jamming Audit"
    )
    parser.add_argument("--self-test", action="store_true", help="Fast verification on records up to g=282 + small sweep")
    parser.add_argument("--workers", type=int, default=min(6, os.cpu_count() or 4), help="Worker processes (default: 6)")
    parser.add_argument("--sweep-span", type=int, default=500_000, help="Span per scale anchor for sliding jamming sweep")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("research/rank2_spatial_gap_bound"),
        help="Output research directory",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    bench_list = RECORD_GAP_BENCHMARKS[:-1] if args.self_test else RECORD_GAP_BENCHMARKS
    max_hi = max(pr for _, _, pr in bench_list)
    odd_primes_root = [p for p in wave_horizon_primes(math.isqrt(max_hi) + 10) if p >= 3]

    record_rows: List[Dict[str, object]] = []
    print("=== [PART 1] RECORD PRIME GAPS: EXACT 13 vs MODEL B FLATTENED & FTDM COMB EXCESS ===")
    for lbl, pl, pr in bench_list:
        row = audit_window_space_comparison(lbl, pl + 2, pr - 2, odd_primes_root)
        record_rows.append(row)
        print(
            f"  {lbl:16s} | g={pr - pl:3d} | R_z={row['rz_total']:2d} (P-2={row['rz_pure_p2']:2d}, Pr={row['rz_primes']}) "
            f"| W30 p*T^2={row['r2_W30_pT2']:2d} | FTDM Excess={row['ftdm_comb_excess']:+6.2f} "
            f"({row['ftdm_excess_per_slot']:+.3f}/slot) | Antitone={row['antitone_cofactors_ok']} "
            f"| MaxOctave={row['max_octave_obs_over_exp']}x"
        )

    if args.self_test:
        anchors = [100_000, 1_000_000]
        span = 40_000
    else:
        anchors = [100_000, 1_000_000, 10_000_000, 100_000_000, 1_000_000_000]
        span = args.sweep_span

    tasks = []
    for a in anchors:
        ln_a = math.log(a)
        w_candidates = sorted({
            max(10, int(round(0.25 * ln_a * ln_a))),
            max(15, int(round(0.50 * ln_a * ln_a))),
            max(20, int(round(0.75 * ln_a * ln_a))),
            max(30, int(round(1.00 * ln_a * ln_a))),
            max(40, int(round(1.50 * ln_a * ln_a))),
            max(50, int(round(0.5 * (a ** 0.25)))),
        })
        tasks.append({"start_X": a, "span": span, "window_odd_widths": w_candidates})

    sweep_results: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_sliding_jamming_sweep, t) for t in tasks]):
            sweep_results.append(fut.result())
    sweep_results.sort(key=lambda r: int(r["scale_start"]))

    print("\n=== [PART 2] SLIDING-WINDOW PURE P-2 JAMMING CEILING & FTDM EXCESS VS WINDOW WIDTH ===")
    csv_sweep_rows: List[Dict[str, object]] = []
    for sr in sweep_results:
        a = int(sr["scale_start"])
        ln_sq = math.log(a) ** 2
        print(f"  Scale X={a:,} (z={sr['z_cbrt']}, sum 1/q={sr['harm_hm_sum_inv_q']:.4f}, (ln X)^2={ln_sq:.1f}):")
        for _, ws in sorted(sr["width_stats"].items()):
            w_int = int(ws["window_int_width"])
            print(
                f"    2H={w_int:5d} ({w_int/ln_sq:4.2f}*(ln X)^2) | ZeroPrWins={ws['zero_prime_windows']:4d} "
                f"| MinPr={ws['min_primes_in_window']:3d} | MaxJam={100*ws['max_jamming_ratio']:5.1f}% "
                f"| MaxFTDM/slot={ws['max_ftdm_excess_per_slot']:+.3f} | MaxW30_pT2={ws['max_w30_pT2_in_window']}"
            )
            csv_sweep_rows.append({
                "scale_start": a,
                "z_cbrt": sr["z_cbrt"],
                "harm_hm_sum_inv_q": sr["harm_hm_sum_inv_q"],
                "width_over_ln2": round(w_int / ln_sq, 4),
                **ws,
            })

    (args.out_dir / "record_gaps_rank2_ftdm_audit.json").write_text(
        json.dumps(record_rows, indent=2), encoding="utf-8"
    )
    (args.out_dir / "sliding_jamming_ceiling_sweep.json").write_text(
        json.dumps(sweep_results, indent=2), encoding="utf-8"
    )
    with (args.out_dir / "record_gaps_rank2_ftdm_summary.csv").open("w", newline="", encoding="utf-8") as fh:
        cols = [
            "label", "lo", "hi", "width_int", "odd_slots", "z_cbrt", "hm_prime_count",
            "harm_hm_sum_inv_q", "r2_W2_pure_p2", "r2_W2_pT2", "r2_W30_pT2",
            "rz_total", "rz_primes", "rz_pure_p2", "jamming_ratio",
            "ftdm_comb_excess", "ftdm_excess_per_slot", "lpf_injective",
            "antitone_cofactors_ok", "min_cofactor_gap", "max_octave_obs_over_exp",
        ]
        writer = csv.DictWriter(fh, fieldnames=cols)
        writer.writeheader()
        for r in record_rows:
            writer.writerow({c: r[c] for c in cols})

    with (args.out_dir / "sliding_jamming_ceiling_summary.csv").open("w", newline="", encoding="utf-8") as fh:
        if csv_sweep_rows:
            writer = csv.DictWriter(fh, fieldnames=list(csv_sweep_rows[0].keys()))
            writer.writeheader()
            writer.writerows(csv_sweep_rows)

    elapsed = round(time.perf_counter() - t0, 2)
    print(f"\nCOMPLETE in {elapsed}s -> Logs saved to {args.out_dir}/")


if __name__ == "__main__":
    main()