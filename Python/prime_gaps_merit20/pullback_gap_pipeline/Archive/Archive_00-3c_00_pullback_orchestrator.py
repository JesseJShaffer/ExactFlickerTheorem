#!/usr/bin/env python3
"""
00_pullback_orchestrator.py  (Script 3 of 3 — 5UP Master Pullback & Frontier Orchestrator)
5UP-MUR / ES_Zeros Non-Sieve Pullback Architecture

Coordinates Script 1 (`01_lucas_pullback_scout.py`) and Script 2 (`02_omc_gap_decomposer.py`)
across a multi-core worker pool on S1-Dextop (Ryzen 5 3600, `os.nice(5)`):
  1. Sequential-to-Non-Sequential Dual-Timing Scheduler:
     Computes the sequential Primorial anchor ln(P_seq(g)) = theta(g), projects down via
     ln(p_1) = kappa * sqrt(theta(g)) onto the interleaved Fibonacci-Lucas pockets
     (F_n < L_{n-1} < F_{n+1} < L_n) bounded by finite ceiling N_max, and splits each
     stage into parallel OMC wheel-block tasks.
  2. Cross-Stage Backward Ratchet & Parallel Scout Dispatch:
     Executes OMC W_30030 window tasks from the Lucas Limiter ceiling downward across
     workers, ratcheting the active ceiling whenever an earlier gap >= g is found so
     higher-altitude work is immediately pruned.
  3. High-Scale Squareorial / Quotient-Shear Frontier Hunter (`--frontier-hunt`):
     Constructs CRT/Quotient-Wave-Shear aligned anchors inside [F_n, L_{n-1}) where
     external primes (17 <= q <= 61) simultaneously strike consecutive Mod-30 wheels
     around Squareorial (900 * X) and Factorial (120 * X) Lighthouses, then scouts and
     decomposes the widest prime gaps in that pocket.
  4. Unified Proof Ledger Compiler:
     Loads `PrimorialLighthouseTree` once in Script 2, certifies endpoints via Hilbert-90
     Norm-1 Torus BLS, verifies the First-Order Square-Onset Wave Sum Bridge
     (`SquareOnsetWaveSumBridge_v1.lean`), and writes `master_pullback_ledger.json`
     and `master_pullback_summary.csv`.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import csv
import importlib.util
import json
import math
import os
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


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


# ============================================================================
# 1. Worker Task Functions for Multiprocessing Pool
# ============================================================================

def _init_worker_priority() -> None:
    try:
        os.nice(5)
    except OSError:
        pass


def _worker_scan_omc_chunk(task: Dict[str, object]) -> Dict[str, object]:
    """
    Worker entrypoint: scans a contiguous range of Mod-30 wheels [k_lo, k_hi)
    backward in `block_wheels` steps, returning the earliest gap >= target_gap.
    """
    t0 = time.perf_counter()
    k_lo = int(task["k_lo"])
    k_hi = int(task["k_hi"])
    block_wheels = int(task["block_wheels"])
    target_gap = int(task["target_gap"])
    stage_n = int(task["stage_n"])
    band_type = str(task["band_type"])

    max_val = 30 * (k_hi + 8)
    root_lim = math.isqrt(max_val) + 30
    active_primes = SCOUT_MOD.wave_horizon_primes(root_lim)
    sq_onsets = SCOUT_MOD.build_additive_square_onsets(active_primes)

    cur_k_end = k_hi
    local_ceiling = 30 * (k_hi + 16)
    best_hit: Optional[Dict[str, object]] = None
    windows_run = 0
    wheels_run = 0

    while cur_k_end > k_lo:
        if 30 * (cur_k_end - block_wheels) >= local_ceiling:
            cur_k_end -= max(1, block_wheels - 4)
            continue
        cur_k0 = max(k_lo, cur_k_end - block_wheels)
        span_w = cur_k_end - cur_k0 + 4
        hits = SCOUT_MOD.scan_omc_wheel_window(
            cur_k0, span_w, active_primes, sq_onsets, target_gap
        )
        windows_run += 1
        wheels_run += span_w
        if hits:
            hits.sort(key=lambda h: h["p_left"])
            earliest = hits[0]
            if earliest["p_left"] < local_ceiling:
                local_ceiling = earliest["p_left"]
                best_hit = {
                    **earliest,
                    "stage_n": stage_n,
                    "band_type": band_type,
                    "target_gap_requested": target_gap,
                }
        cur_k_end = cur_k0

    return {
        "task_id": task["task_id"],
        "stage_n": stage_n,
        "windows_run": windows_run,
        "wheels_run": wheels_run,
        "best_hit": best_hit,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def _worker_probe_resonance_anchor(task: Dict[str, object]) -> Dict[str, object]:
    """
    Worker entrypoint for high-scale (`--frontier-hunt`) OMC window scanning
    around a Quotient-Wave-Shear / Squareorial aligned wheel coordinate `K0`.
    """
    t0 = time.perf_counter()
    K0 = int(task["K0"])
    num_wheels = int(task["num_wheels"])
    min_gap = int(task["min_gap"])
    stage_n = int(task["stage_n"])
    anchor_label = str(task["anchor_label"])

    max_val = 30 * (K0 + num_wheels + 4)
    root_lim = math.isqrt(max_val) + 30
    active_primes = SCOUT_MOD.wave_horizon_primes(root_lim)
    sq_onsets = SCOUT_MOD.build_additive_square_onsets(active_primes)

    hits = SCOUT_MOD.scan_omc_wheel_window(
        K0, num_wheels, active_primes, sq_onsets, min_gap
    )
    best_by_gap: Optional[Dict[str, object]] = None
    if hits:
        hits.sort(key=lambda h: (-h["gap"], h["p_left"]))
        top = hits[0]
        best_by_gap = {
            **top,
            "stage_n": stage_n,
            "band_type": anchor_label,
            "target_gap_requested": min_gap,
        }

    return {
        "anchor_label": anchor_label,
        "K0": K0,
        "num_wheels": num_wheels,
        "hits_count": len(hits),
        "best_hit": best_by_gap,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ============================================================================
# 2. Parallel Backward Pullback Orchestration for Target Gaps
# ============================================================================

def orchestrate_target_gap_pullback(
    target_gap: int,
    lighthouse,
    n_max_ceiling: int = (1 << 64),
    kappa_lo: float = 0.96,
    kappa_hi: float = 1.36,
    workers: int = 4,
    block_wheels: int = 20_000,
    contiguous_cutoff: int = 600_000_000,
    out_dir: Path = Path("pullback_gap_pipeline"),
) -> Dict[str, object]:
    """
    Coordinates parallel stage pullback scouting (Script 1) + exact BLS/13-species
    decomposition (Script 2) for a single `target_gap`, recording the exact
    Sequential Primorial vs. Non-Sequential First-Incidence compression metrics.
    """
    t0 = time.perf_counter()
    small_p = SCOUT_MOD.wave_horizon_primes(max(5_000, target_gap + 100))
    sched = SCOUT_MOD.compute_pullback_schedule(
        target_gap, n_max_ceiling, small_p, kappa_lo=kappa_lo, kappa_hi=kappa_hi
    )

    ratchet_ceiling = int(sched["pullback_coord_hi"]) + 30 * 64
    discovered_candidates: List[Dict[str, object]] = []
    total_windows = 0
    total_wheels = 0

    with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker_priority) as pool:
        for st in sched["stages"]:
            st_lo = int(st["start_coord"])
            st_hi = int(st["end_coord"])
            if st_lo >= ratchet_ceiling:
                continue
            eff_hi = min(st_hi, ratchet_ceiling)

            if eff_hi <= contiguous_cutoff:
                k_lo = max(0, st_lo // 30 - 2)
                k_hi = eff_hi // 30 + 2
                total_k = max(1, k_hi - k_lo)
                n_chunks = min(workers, max(1, total_k // max(1, block_wheels // 2)))
                chunk_w = (total_k + n_chunks - 1) // n_chunks
                tasks = []
                for c_idx in range(n_chunks):
                    c_hi = k_hi - c_idx * chunk_w
                    c_lo = max(k_lo, c_hi - chunk_w)
                    if c_hi > c_lo:
                        tasks.append({
                            "task_id": f"st{st['stage_n']}_c{c_idx}",
                            "k_lo": c_lo,
                            "k_hi": c_hi + 2,
                            "block_wheels": block_wheels,
                            "target_gap": target_gap,
                            "stage_n": st["stage_n"],
                            "band_type": st["band_type"],
                        })
                futures = [pool.submit(_worker_scan_omc_chunk, t) for t in tasks]
                for fut in as_completed(futures):
                    res = fut.result()
                    total_windows += int(res["windows_run"])
                    total_wheels += int(res["wheels_run"])
                    bh = res["best_hit"]
                    if bh is not None and int(bh["p_left"]) < ratchet_ceiling:
                        ratchet_ceiling = int(bh["p_left"])
                        discovered_candidates.append(bh)

    discovered_candidates.sort(key=lambda c: int(c["p_left"]))
    cand_jsonl = out_dir / f"orchestrated_candidates_g{target_gap}.jsonl"
    with cand_jsonl.open("w", encoding="utf-8") as fh:
        for c in discovered_candidates:
            fh.write(json.dumps(c) + "\n")

    decomposed_reports = DECOMP_MOD.process_candidate_jsonl(
        [cand_jsonl], lighthouse, prune_above_earliest=True
    )
    earliest_decomp = decomposed_reports[0] if decomposed_reports else None

    ln_Pseq = float(sched["sequential_primorial_ln_Pseq"])
    sqrt_ln_Pseq = float(sched["sqrt_ln_Pseq"])
    if earliest_decomp is not None:
        p1 = int(earliest_decomp["p_left"])
        ln_p1 = math.log(p1)
        kappa_obs = ln_p1 / sqrt_ln_Pseq if sqrt_ln_Pseq > 0 else 0.0
        log_compression_ratio = ln_Pseq / ln_p1 if ln_p1 > 0 else 0.0
    else:
        ln_p1 = 0.0
        kappa_obs = 0.0
        log_compression_ratio = 0.0

    return {
        "target_gap": target_gap,
        "n_max_ceiling": n_max_ceiling,
        "sequential_primorial_ln_Pseq": ln_Pseq,
        "sqrt_ln_Pseq": sqrt_ln_Pseq,
        "observed_ln_p1": round(ln_p1, 4),
        "observed_kappa_ln_p1_over_sqrt_ln_Pseq": round(kappa_obs, 4),
        "log_scale_compression_ln_Pseq_over_ln_p1": round(log_compression_ratio, 2),
        "windows_scanned": total_windows,
        "wheels_scanned": total_wheels,
        "integers_covered": 30 * total_wheels,
        "candidates_found": len(discovered_candidates),
        "certified_earliest_gap": earliest_decomp,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ============================================================================
# 3. High-Scale Quotient-Shear & Squareorial Frontier Hunter
# ============================================================================

def build_shear_aligned_frontier_anchors(
    stage_n: int,
    n_max_ceiling: int,
    num_anchors: int = 8,
) -> List[Tuple[int, str]]:
    """
    Builds high-resonance wheel coordinates K0 inside the primary Lucas pocket
    [F_n, L_{n-1}) where:
      - Squareorial harmonic 900 = (5#)^2 divides 30 * K0, and
      - Quotient Wave Shears for primes q in (17, 19, 23) align to strike adjacent
        inner Mod-30 slots (-1, +1, +7) around the Squareorial center, plus
      - PseudoCube q^3 and PseudoSquare q^2 anchors inside [F_n, L_{n-1}).
    """
    fib, lucas = SCOUT_MOD.build_dual_timing_chain(max(220, stage_n + 5))
    lo = min(n_max_ceiling, fib[stage_n])
    hi = min(n_max_ceiling, lucas[stage_n - 1])
    if hi <= lo:
        hi = min(n_max_ceiling, fib[stage_n + 1])

    anchors: List[Tuple[int, str]] = []

    mod_17_19_23 = 17 * 19 * 23  # 7,429
    r17 = (-1 * pow(900, -1, 17)) % 17
    r19 = (1 * pow(900, -1, 19)) % 19
    r23 = (-7 * pow(900, -1, 23)) % 23

    m1, m2, m3 = 17, 19, 23
    M1, M2, M3 = m2 * m3, m1 * m3, m1 * m2
    x_crt = (
        r17 * M1 * pow(M1, -1, m1)
        + r19 * M2 * pow(M2, -1, m2)
        + r23 * M3 * pow(M3, -1, m3)
    ) % mod_17_19_23

    period_coord = 900 * mod_17_19_23  # 6,686,100
    base_coord = 900 * x_crt
    first_x = max(0, (hi - base_coord) // period_coord)
    for idx in range(max(1, num_anchors // 2)):
        coord = base_coord + (first_x - idx) * period_coord
        if lo <= coord <= hi:
            k0 = max(0, coord // 30)
            anchors.append((k0, f"SQUAREORIAL_SHEAR_17_19_23_F{stage_n}_#{idx+1}"))

    q_cube = int(round(hi ** (1.0 / 3.0)))
    small_primes = SCOUT_MOD.wave_horizon_primes(max(500, min(50_000, q_cube + 200)))
    cube_primes = [p for p in small_primes if lo <= p**3 <= hi]
    for p in reversed(cube_primes[-max(1, num_anchors // 2):]):
        k0 = (p**3) // 30
        anchors.append((k0, f"PSEUDOCUBE_{p}^3_LOCK_F{stage_n}"))

    step = max(900, (hi - lo) // max(1, num_anchors))
    cur = (hi // 900) * 900
    while len(anchors) < num_anchors and cur >= lo:
        anchors.append((cur // 30, f"LUCAS_LIMITER_PULLBACK_900k_F{stage_n}"))
        cur -= step

    return anchors[:num_anchors]


def run_frontier_pocket_hunt(
    stage_n: int,
    lighthouse,
    n_max_ceiling: int = (1 << 64),
    min_gap: int = 200,
    num_anchors: int = 8,
    wheels_per_anchor: int = 15_000,
    workers: int = 4,
    out_dir: Path = Path("pullback_gap_pipeline"),
) -> Dict[str, object]:
    t0 = time.perf_counter()
    anchors = build_shear_aligned_frontier_anchors(stage_n, n_max_ceiling, num_anchors=num_anchors)
    tasks = [
        {
            "K0": max(0, k_center - wheels_per_anchor // 2),
            "num_wheels": wheels_per_anchor,
            "min_gap": min_gap,
            "stage_n": stage_n,
            "anchor_label": label,
        }
        for k_center, label in anchors
    ]

    best_hits: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker_priority) as pool:
        futures = [pool.submit(_worker_probe_resonance_anchor, t) for t in tasks]
        for fut in as_completed(futures):
            res = fut.result()
            if res["best_hit"] is not None:
                best_hits.append(res["best_hit"])

    best_hits.sort(key=lambda h: (-int(h["gap"]), int(h["p_left"])))
    decomposed_top: List[Dict[str, object]] = []
    for hit in best_hits[:3]:
        rep = DECOMP_MOD.decompose_gap_corridor(
            int(hit["p_left"]),
            int(hit["p_right"]),
            lighthouse,
            stage_n=stage_n,
            band_type=str(hit["band_type"]),
        )
        decomposed_top.append(rep)

    out_path = out_dir / f"frontier_hunt_F{stage_n}.json"
    payload = {
        "stage_n": stage_n,
        "n_max_ceiling": n_max_ceiling,
        "anchors_probed": len(tasks),
        "wheels_per_anchor": wheels_per_anchor,
        "integers_probed": 30 * len(tasks) * wheels_per_anchor,
        "qualifying_corridors_found": len(best_hits),
        "top_decomposed_gaps": decomposed_top,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }
    out_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    return payload


# ============================================================================
# 4. Master CSV/JSON Writers & Built-in Self-Test Suite
# ============================================================================

def write_master_csv(results: Sequence[Dict[str, object]], csv_path: Path) -> None:
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.writer(fh)
        writer.writerow([
            "target_gap_g",
            "p_left_first",
            "p_right_first",
            "actual_gap",
            "digits",
            "merit",
            "stage_F_n",
            "ln_P_seq",
            "sqrt_ln_P_seq",
            "ln_p1",
            "kappa_ratio",
            "log_compression_factor",
            "mod30_slots_closed",
            "delta_sq_mod30",
            "delta_sq_mod120",
            "species_13_histogram",
            "elapsed_ms",
        ])
        for r in results:
            cert = r["certified_earliest_gap"]
            if cert is None:
                continue
            sb = cert["square_onset_wave_bridge"]
            writer.writerow([
                r["target_gap"],
                cert["p_left"],
                cert["p_right"],
                cert["gap_g"],
                cert["digits"],
                cert["cramer_shanks_merit"],
                cert["stage_n"],
                r["sequential_primorial_ln_Pseq"],
                r["sqrt_ln_Pseq"],
                r["observed_ln_p1"],
                r["observed_kappa_ln_p1_over_sqrt_ln_Pseq"],
                r["log_scale_compression_ln_Pseq_over_ln_p1"],
                cert["mod30_prefix_safe_slots_closed"],
                sb["delta_sq_mod_30"],
                sb["delta_sq_mod_120"],
                json.dumps(cert["species_13_histogram"], separators=(",", ":")),
                r["elapsed_ms"],
            ])


def run_self_tests(lighthouse, workers: int, out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    calib_specs = [
        (34, 100_000, 0.85, 1.55, 1327, 1361),
        (72, 200_000, 0.95, 1.45, 31397, 31469),
        (148, 10_000_000, 0.95, 1.35, 2_010_733, 2_010_881),
    ]
    master_rows: List[Dict[str, object]] = []
    for g_val, n_cap, klo, khi, exp_pl, exp_pr in calib_specs:
        rep = orchestrate_target_gap_pullback(
            g_val,
            lighthouse,
            n_max_ceiling=n_cap,
            kappa_lo=klo,
            kappa_hi=khi,
            workers=workers,
            out_dir=out_dir,
        )
        cert = rep["certified_earliest_gap"]
        assert cert is not None, f"Failed to pull back g={g_val}"
        assert cert["p_left"] == exp_pl and cert["p_right"] == exp_pr, (
            f"Pullback mismatch for g={g_val}: got {cert['p_left']}->{cert['p_right']}"
        )
        master_rows.append(rep)

    frontier_rep = run_frontier_pocket_hunt(
        stage_n=43,
        lighthouse=lighthouse,
        n_max_ceiling=(1 << 64),
        min_gap=180,
        num_anchors=6,
        wheels_per_anchor=8_000,
        workers=workers,
        out_dir=out_dir,
    )
    assert frontier_rep["qualifying_corridors_found"] >= 1
    top_f = frontier_rep["top_decomposed_gaps"][0]
    assert top_f["endpoints_certified_bls_torus"] and top_f["square_onset_wave_bridge"]["identity_verified"]

    master_json = out_dir / "master_pullback_ledger.json"
    master_csv = out_dir / "master_pullback_summary.csv"
    master_json.write_text(json.dumps(master_rows, indent=2), encoding="utf-8")
    write_master_csv(master_rows, master_csv)

    print("00_PULLBACK_ORCHESTRATOR END-TO-END SELF-TEST PASS:")
    for r in master_rows:
        c = r["certified_earliest_gap"]
        print(
            f"  [Pullback g={r['target_gap']:>3}] {c['p_left']:>9,d} -> {c['p_right']:>9,d} | "
            f"Stage F_{c['stage_n']} | ln(P_seq)={r['sequential_primorial_ln_Pseq']:>6.2f} -> "
            f"ln(p_1)={r['observed_ln_p1']:>6.2f} (kappa={r['observed_kappa_ln_p1_over_sqrt_ln_Pseq']:.4f}, "
            f"{r['log_scale_compression_ln_Pseq_over_ln_p1']}x log-compression) | "
            f"Species={c['species_13_histogram']} ({r['elapsed_ms']} ms)"
        )
    print(
        f"  [Frontier Pocket F_43 Hunt] Probed {frontier_rep['anchors_probed']} Squareorial/Shear anchors "
        f"({frontier_rep['integers_probed']:,} ints) -> Top Certified Gap g={top_f['gap_g']} at "
        f"{top_f['p_left']:,} -> {top_f['p_right']:,} (Merit={top_f['cramer_shanks_merit']}, "
        f"Species={top_f['species_13_histogram']}, {frontier_rep['elapsed_ms']} ms)"
    )
    print(f"Saved master ledgers -> {master_json} and {master_csv}")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Script 3: 5UP Master Pullback & Frontier Orchestrator"
    )
    parser.add_argument("--self-test", action="store_true", help="Run end-to-end 3-script calibration & frontier self-test")
    parser.add_argument("--target-gaps", type=int, nargs="*", help="Target even gap(s) g to pull back and decompose")
    parser.add_argument("--frontier-hunt", type=int, metavar="STAGE_N", help="Run high-scale Squareorial/Shear hunt in pocket [F_n, L_{n-1})")
    parser.add_argument("--min-gap", type=int, default=220, help="Min gap threshold for --frontier-hunt")
    parser.add_argument("--anchors", type=int, default=8, help="Number of Shear/Squareorial anchors for --frontier-hunt")
    parser.add_argument("--wheels-per-anchor", type=int, default=15_000, help="Mod-30 wheels per anchor window")
    parser.add_argument("--n-max", type=int, default=(1 << 64), help="Finite integer ceiling N_max (default: 2^64)")
    parser.add_argument("--kappa-lo", type=float, default=0.96, help="Lower sqrt(ln P_seq) compression bound")
    parser.add_argument("--kappa-hi", type=float, default=1.36, help="Upper sqrt(ln P_seq) compression bound")
    parser.add_argument("--workers", type=int, default=min(6, os.cpu_count() or 4), help="Parallel worker processes (default: up to 6)")
    parser.add_argument("--lighthouse-b", type=int, default=250_000, help="Primorial Lighthouse bound B")
    parser.add_argument("--out-dir", type=Path, default=Path("pullback_gap_pipeline"), help="Pipeline output directory")
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    lighthouse = DECOMP_MOD.PrimorialLighthouseTree(limit=args.lighthouse_b)

    if args.self_test or (not args.target_gaps and not args.frontier_hunt):
        run_self_tests(lighthouse, args.workers, args.out_dir)
        if not args.target_gaps and not args.frontier_hunt:
            return

    if args.target_gaps:
        rows = []
        for g in args.target_gaps:
            rep = orchestrate_target_gap_pullback(
                g,
                lighthouse,
                n_max_ceiling=args.n_max,
                kappa_lo=args.kappa_lo,
                kappa_hi=args.kappa_hi,
                workers=args.workers,
                out_dir=args.out_dir,
            )
            rows.append(rep)
            c = rep["certified_earliest_gap"]
            if c:
                print(
                    f"[Pullback g={g}] Earliest Certified: {c['p_left']:,} -> {c['p_right']:,} "
                    f"(g={c['gap_g']}, Stage F_{c['stage_n']}, kappa={rep['observed_kappa_ln_p1_over_sqrt_ln_Pseq']}) "
                    f"| Species={c['species_13_histogram']} ({rep['elapsed_ms']} ms)"
                )
            else:
                sqrt_th = rep["sqrt_ln_Pseq"]
                est_ln_p1 = 1.28 * sqrt_th
                est_digits = int(round(est_ln_p1 / 2.302585093))
                rec_p = min(409, max(53, int(round(est_ln_p1 * 1.05))))
                print(
                    f"[Pullback g={g}] Exceeds contiguous O(sqrt(X)) ceiling (ln(P_seq)={rep['sequential_primorial_ln_Pseq']:.1f}, "
                    f"sqrt(ln P_seq)={sqrt_th:.2f} -> target scale ~{est_digits} digits). "
                    f"Route to Script 4: python3 03_primorial_shear_record_hunter.py --mode primorial-shear --primorial-p {rec_p}"
                )
        out_json = args.out_dir / "master_pullback_ledger.json"
        out_csv = args.out_dir / "master_pullback_summary.csv"
        out_json.write_text(json.dumps(rows, indent=2), encoding="utf-8")
        write_master_csv(rows, out_csv)
        print(f"Saved master pullback ledgers -> {out_json} and {out_csv}")

    if args.frontier_hunt:
        f_rep = run_frontier_pocket_hunt(
            stage_n=args.frontier_hunt,
            lighthouse=lighthouse,
            n_max_ceiling=args.n_max,
            min_gap=args.min_gap,
            num_anchors=args.anchors,
            wheels_per_anchor=args.wheels_per_anchor,
            workers=args.workers,
            out_dir=args.out_dir,
        )
        print(
            f"\n[Frontier Hunt Stage F_{args.frontier_hunt}] Probed {f_rep['anchors_probed']} anchors "
            f"({f_rep['integers_probed']:,} ints) in {f_rep['elapsed_ms']} ms:"
        )
        for td in f_rep["top_decomposed_gaps"]:
            print(
                f"  Certified Gap g={td['gap_g']} at {td['p_left']:,} -> {td['p_right']:,} "
                f"(Merit={td['cramer_shanks_merit']}, {td['digits']}d) | "
                f"Species={td['species_13_histogram']}"
            )


if __name__ == "__main__":
    main()