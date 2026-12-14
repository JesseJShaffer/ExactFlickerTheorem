#!/usr/bin/env python3
"""
03b_stepback_merit20_ratchet.py
Automated Backward-Stepping Primorial-Shear Ratchet for Merit >= 22.0
Forwards --batch-size and --filter-width (default 1234) to Script 4.
"""

from __future__ import annotations

import argparse
import json
import math
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional

PRIMES_LADDER = [
    13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
    163, 167, 173, 179, 181, 191, 193, 197, 199
]


def estimate_ln_base(p_max: int, odd_divisor: int, shear_locks: int, multipliers: int) -> float:
    idx = PRIMES_LADDER.index(p_max)
    ln_primorial = (
        sum(math.log(p) for p in (2, 3, 5, 7, 11))
        + sum(math.log(p) for p in PRIMES_LADDER[: idx + 1])
    )
    ln_div = math.log(max(1, odd_divisor))
    ext_primes = PRIMES_LADDER[idx + 1 : idx + 1 + shear_locks]
    ln_locks = sum(math.log(p) for p in ext_primes)
    ln_mult = math.log(max(2, multipliers // 2))
    return max(10.0, ln_primorial - ln_div + ln_locks + ln_mult)


def run_single_stage(
    hunter_script: Path,
    p_m: int,
    odd_divisor: int,
    shear_locks: int,
    tensor_mode: str,
    corridor_radius: int,
    filter_width: int,
    multipliers: int,
    batch_size: int,
    core_radius: int,
    top_k_probe: int,
    shear_limit: int,
    workers: int,
    out_dir: Path,
) -> Optional[Dict]:
    cmd = [
        sys.executable,
        str(hunter_script),
        "--mode", "primorial-shear",
        "--primorial-p", str(p_m),
        "--odd-divisor", str(odd_divisor),
        "--shear-locks", str(shear_locks),
        "--tensor-mode", tensor_mode,
        "--corridor-radius", str(corridor_radius),
        "--filter-width", str(filter_width),
        "--multipliers", str(multipliers),
        "--batch-size", str(batch_size),
        "--core-radius", str(core_radius),
        "--top-k-probe", str(top_k_probe),
        "--workers", str(workers),
    ]
    if shear_limit > 0:
        cmd.extend(["--shear-limit", str(shear_limit)])

    print(
        f"\n>>> [STEP-BACK PROBE] p={p_m}# // {odd_divisor} | locks={shear_locks} ({tensor_mode}, "
        f"W={filter_width}) | mult={multipliers:,} | batch={batch_size} | radius={core_radius} | probe={top_k_probe}"
    )
    subprocess.run(cmd, check=True)

    mode_path = out_dir / f"primorial_shear_p{p_m}_d{odd_divisor}_s{shear_locks}_{tensor_mode}.json"
    fallback_path = out_dir / f"primorial_shear_p{p_m}_d{odd_divisor}_s{shear_locks}.json"
    report_path = mode_path if mode_path.is_file() else fallback_path
    if not report_path.is_file():
        return None
    with report_path.open("r", encoding="utf-8") as fh:
        return json.load(fh)


def main() -> None:
    parser = argparse.ArgumentParser(description="Backward-stepping Merit >= 22 ratchet with W=1234 Matched Filter")
    parser.add_argument("--start-p", type=int, default=37, help="Starting primorial prime p_m")
    parser.add_argument("--min-p", type=int, default=13, help="Minimum primorial prime to step back to")
    parser.add_argument("--step-stride", type=int, default=1, help="Number of prime steps per pullback")
    parser.add_argument("--odd-divisor", type=int, default=1, help="Odd divisor D (default 1 keeps 3*5*7 intact)")
    parser.add_argument("--base-locks", type=int, default=6, help="Initial shear lock count (when --target-top-p is 0)")
    parser.add_argument("--max-locks", type=int, default=8, help="Escalated shear lock count on near-miss")
    parser.add_argument(
        "--target-top-p",
        type=int,
        default=0,
        help="If > 0 (e.g. 53, 59, 61), dynamically sets shear-locks at each p_m so M * Q_lock == target_top_p#",
    )
    parser.add_argument(
        "--tensor-mode",
        choices=("bipartite-floor", "resonant-corridor", "directed-corridor", "sequential"),
        default="bipartite-floor",
        help="Primary Burau tensor state mode",
    )
    parser.add_argument("--corridor-radius", type=int, default=550, help="Inner corridor radius for Burau lock optimization")
    parser.add_argument("--filter-width", type=int, default=1234, help="5-window sliding matched filter width W")
    parser.add_argument("--multipliers", type=int, default=3145728, help="Base multipliers per stage")
    parser.add_argument("--boost-multipliers", type=int, default=6291456, help="Boosted multipliers on near-miss")
    parser.add_argument("--batch-size", type=int, default=16384, help="Multipliers per byte-lane batch")
    parser.add_argument("--top-k-probe", type=int, default=480, help="5-window matched-filter troughs probed per batch")
    parser.add_argument("--escalate-merit", type=float, default=15.0, help="Merit threshold to trigger resonant boost")
    parser.add_argument("--target-merit", type=float, default=22.0, help="Target merit stopping criterion")
    parser.add_argument("--shear-limit", type=int, default=40000, help="External shear prime horizon")
    parser.add_argument("--workers", type=int, default=6, help="Worker processes")
    args = parser.parse_args()

    hunter_script = Path("03_primorial_shear_record_hunter.py")
    out_dir = Path("pullback_gap_pipeline")
    out_dir.mkdir(parents=True, exist_ok=True)

    ladder_slice = [p for p in PRIMES_LADDER if args.min_p <= p <= args.start_p]
    ladder_slice.reverse()

    ratchet_history: List[Dict] = []
    global_best_merit = 0.0
    global_best_event: Optional[Dict] = None

    t0 = time.perf_counter()
    for step_idx, p_m in enumerate(ladder_slice[:: args.step_stride]):
        if args.target_top_p > p_m:
            stage_locks = len([p for p in PRIMES_LADDER if p_m < p <= args.target_top_p])
        else:
            stage_locks = args.base_locks

        ln_est = estimate_ln_base(p_m, args.odd_divisor, stage_locks, args.multipliers)
        auto_radius = max(950, min(1150, int(math.ceil(16.5 * ln_est / 10.0) * 10)))

        report = run_single_stage(
            hunter_script=hunter_script,
            p_m=p_m,
            odd_divisor=args.odd_divisor,
            shear_locks=stage_locks,
            tensor_mode=args.tensor_mode,
            corridor_radius=args.corridor_radius,
            filter_width=args.filter_width,
            multipliers=args.multipliers,
            batch_size=args.batch_size,
            core_radius=auto_radius,
            top_k_probe=args.top_k_probe,
            shear_limit=args.shear_limit,
            workers=args.workers,
            out_dir=out_dir,
        )
        if not report or not report.get("top_events"):
            continue

        top_ev = report["top_events"][0]
        stage_merit = float(top_ev["merit"])
        stage_gap = int(top_ev["gap"])
        floor_gap = int(report.get("guaranteed_inner_gap_floor", 0))

        print(
            f"    [STAGE RESULT] p={p_m}# // {args.odd_divisor} | locks={stage_locks} | "
            f"Floor={floor_gap} | Best Gap={stage_gap} ({top_ev['digits']}d) | "
            f"Merit={stage_merit:.4f}"
        )

        if stage_merit > global_best_merit:
            global_best_merit = stage_merit
            global_best_event = {
                "primorial_p": p_m,
                "locks": stage_locks,
                "tensor_mode": args.tensor_mode,
                **top_ev,
            }

        ratchet_history.append({
            "step": step_idx,
            "primorial_p": p_m,
            "odd_divisor": args.odd_divisor,
            "shear_locks": stage_locks,
            "tensor_mode": args.tensor_mode,
            "guaranteed_inner_gap_floor": floor_gap,
            "best_gap": stage_gap,
            "best_merit": stage_merit,
            "digits": top_ev["digits"],
        })

        if stage_merit >= args.target_merit:
            print(f"\n[TARGET HIT] Merit {stage_merit:.4f} >= {args.target_merit} achieved at p={p_m}#!")
            break

        if stage_merit >= args.escalate_merit:
            alt_mode = "resonant-corridor" if args.tensor_mode == "bipartite-floor" else "bipartite-floor"
            boost_locks = stage_locks if args.target_top_p > p_m else max(stage_locks, args.max_locks)
            print(
                f"    [ESCALATE] Merit {stage_merit:.4f} >= {args.escalate_merit}: "
                f"probing {boost_locks} locks ({alt_mode}) & {args.boost_multipliers:,} multipliers..."
            )
            boost_rep = run_single_stage(
                hunter_script=hunter_script,
                p_m=p_m,
                odd_divisor=args.odd_divisor,
                shear_locks=boost_locks,
                tensor_mode=alt_mode,
                corridor_radius=args.corridor_radius,
                filter_width=args.filter_width,
                multipliers=args.boost_multipliers,
                batch_size=args.batch_size,
                core_radius=auto_radius,
                top_k_probe=args.top_k_probe,
                shear_limit=args.shear_limit,
                workers=args.workers,
                out_dir=out_dir,
            )
            if boost_rep and boost_rep.get("top_events"):
                b_ev = boost_rep["top_events"][0]
                b_merit = float(b_ev["merit"])
                if b_merit > global_best_merit:
                    global_best_merit = b_merit
                    global_best_event = {
                        "primorial_p": p_m,
                        "locks": boost_locks,
                        "tensor_mode": alt_mode,
                        **b_ev,
                    }
                if b_merit >= args.target_merit:
                    print(f"\n[TARGET HIT ON BOOST] Merit {b_merit:.4f} >= {args.target_merit} at p={p_m}#!")
                    break

        print(f"    [STEP BACK] Merit {stage_merit:.4f} < {args.target_merit:.1f} -> stepping down primorial ladder...")

    tag_top = f"_top{args.target_top_p}" if args.target_top_p > 0 else ""
    summary_path = out_dir / f"stepback_ratchet_p{args.start_p}_to_p{args.min_p}_d{args.odd_divisor}{tag_top}.json"
    with summary_path.open("w", encoding="utf-8") as fh:
        json.dump({
            "elapsed_sec": round(time.perf_counter() - t0, 2),
            "global_best_merit": global_best_merit,
            "global_best_event": global_best_event,
            "ratchet_history": ratchet_history,
        }, fh, indent=2)
    print(f"\n=== RATCHET COMPLETE | Global Best Merit: {global_best_merit:.4f} | Saved -> {summary_path} ===")


if __name__ == "__main__":
    main()