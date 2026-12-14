#!/usr/bin/env python3
"""
03b_stepback_merit20_ratchet.py
Automated Backward-Stepping Primorial-Shear Ratchet for Merit >= 20.0
Wraps 03_primorial_shear_record_hunter.py on S1-Dextop (Ryzen 5 3600).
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
    23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
    163, 167, 173, 179, 181, 191, 193, 197, 199
]


def estimate_ln_base(p_max: int, odd_divisor: int, shear_locks: int, multipliers: int) -> float:
    idx = PRIMES_LADDER.index(p_max)
    ln_primorial = sum(math.log(p) for p in PRIMES_LADDER[: idx + 1]) + math.log(2.0)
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
    multipliers: int,
    core_radius: int,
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
        "--multipliers", str(multipliers),
        "--core-radius", str(core_radius),
        "--workers", str(workers),
    ]
    if shear_limit > 0:
        cmd.extend(["--shear-limit", str(shear_limit)])

    print(f"\n>>> [STEP-BACK PROBE] p={p_m}# // {odd_divisor} | locks={shear_locks} | "
          f"mult={multipliers:,} | radius={core_radius}")
    subprocess.run(cmd, check=True)

    report_path = out_dir / f"primorial_shear_p{p_m}_d{odd_divisor}_s{shear_locks}.json"
    if not report_path.is_file():
        return None
    with report_path.open("r", encoding="utf-8") as fh:
        return json.load(fh)


def main() -> None:
    parser = argparse.ArgumentParser(description="Backward-stepping Merit >= 20 ratchet")
    parser.add_argument("--start-p", type=int, default=89, help="Starting primorial prime p_m")
    parser.add_argument("--min-p", type=int, default=31, help="Minimum primorial prime to step back to")
    parser.add_argument("--step-stride", type=int, default=1, help="Number of prime steps per pullback")
    parser.add_argument("--odd-divisor", type=int, default=1,
                        help="Odd divisor D (default 1 keeps 3*5*7 intact for 54%% higher core density)")
    parser.add_argument("--base-locks", type=int, default=4, help="Initial shear lock count")
    parser.add_argument("--max-locks", type=int, default=6, help="Escalated shear lock count on near-miss")
    parser.add_argument("--multipliers", type=int, default=393216, help="Base multipliers per stage")
    parser.add_argument("--boost-multipliers", type=int, default=1572864,
                        help="Boosted multipliers when stage merit >= escalate-merit")
    parser.add_argument("--escalate-merit", type=float, default=13.5,
                        help="Merit threshold to trigger a deep boost pass before stepping back")
    parser.add_argument("--target-merit", type=float, default=20.0, help="Target merit stopping criterion")
    parser.add_argument("--shear-limit", type=int, default=25000, help="External shear prime horizon")
    parser.add_argument("--workers", type=int, default=6, help="Worker processes")
    args = parser.parse_args()

    hunter_script = Path("03_primorial_shear_record_hunter.py")
    out_dir = Path("pullback_gap_pipeline")
    out_dir.mkdir(parents=True, exist_ok=True)

    ladder_slice = [p for p in PRIMES_LADDER if args.min_p <= p <= args.start_p]
    ladder_slice.reverse()  # Step backward: start_p -> min_p

    ratchet_history: List[Dict] = []
    global_best_merit = 0.0
    global_best_event: Optional[Dict] = None

    t0 = time.perf_counter()
    for step_idx, p_m in enumerate(ladder_slice[:: args.step_stride]):
        ln_est = estimate_ln_base(p_m, args.odd_divisor, args.base_locks, args.multipliers)
        # Ensure core radius comfortably covers a Merit 24 gap (24 * ln_est / 2)
        auto_radius = max(550, int(math.ceil(13.0 * ln_est / 10.0) * 10))

        report = run_single_stage(
            hunter_script=hunter_script,
            p_m=p_m,
            odd_divisor=args.odd_divisor,
            shear_locks=args.base_locks,
            multipliers=args.multipliers,
            core_radius=auto_radius,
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

        print(f"    [STAGE RESULT] p={p_m}# // {args.odd_divisor} | "
              f"Floor={floor_gap} | Best Gap={stage_gap} ({top_ev['digits']}d) | "
              f"Merit={stage_merit:.4f}")

        if stage_merit > global_best_merit:
            global_best_merit = stage_merit
            global_best_event = {"primorial_p": p_m, "locks": args.base_locks, **top_ev}

        ratchet_history.append({
            "step": step_idx,
            "primorial_p": p_m,
            "odd_divisor": args.odd_divisor,
            "shear_locks": args.base_locks,
            "guaranteed_inner_gap_floor": floor_gap,
            "best_gap": stage_gap,
            "best_merit": stage_merit,
            "digits": top_ev["digits"],
        })

        if stage_merit >= args.target_merit:
            print(f"\n[TARGET HIT] Merit {stage_merit:.4f} >= {args.target_merit} achieved at p={p_m}#!")
            break

        # If promising (or if we want to test deeper locks at this scale before stepping back)
        if stage_merit >= args.escalate_merit and args.max_locks > args.base_locks:
            print(f"    [ESCALATE] Merit {stage_merit:.4f} >= {args.escalate_merit}: "
                  f"boosting to {args.max_locks} shear locks & {args.boost_multipliers:,} multipliers...")
            boost_rep = run_single_stage(
                hunter_script=hunter_script,
                p_m=p_m,
                odd_divisor=args.odd_divisor,
                shear_locks=args.max_locks,
                multipliers=args.boost_multipliers,
                core_radius=auto_radius + 150,
                shear_limit=args.shear_limit,
                workers=args.workers,
                out_dir=out_dir,
            )
            if boost_rep and boost_rep.get("top_events"):
                b_ev = boost_rep["top_events"][0]
                b_merit = float(b_ev["merit"])
                if b_merit > global_best_merit:
                    global_best_merit = b_merit
                    global_best_event = {"primorial_p": p_m, "locks": args.max_locks, **b_ev}
                if b_merit >= args.target_merit:
                    print(f"\n[TARGET HIT ON BOOST] Merit {b_merit:.4f} >= {args.target_merit} at p={p_m}#!")
                    break

        print(f"    [STEP BACK] Merit {stage_merit:.4f} < {args.target_merit:.1f} -> stepping down primorial ladder...")

    summary_path = out_dir / f"stepback_ratchet_p{args.start_p}_to_p{args.min_p}_d{args.odd_divisor}.json"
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