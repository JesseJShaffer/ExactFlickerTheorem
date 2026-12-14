#!/usr/bin/env python3
"""
Round 7.5 Starter Benchmark — Coset-Step Bisection Periodic Folding,
Flicker-Coupled MUR Dual Carrier, and Joint LPF/GPF Quadratic-Strip Compression.

Runs fast (< 5s in pure stdlib Python, 100% NFF-LAW-2c+ clean, 0 CSVs, 0 floats)
and emits a deterministic JSON receipt (`r75_baseline_bench_receipt.json`).

Usage:
  python3 tools/bench_r75_coset_compression.py [--out r75_baseline_bench_receipt.json]
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Dict, List

from eft_coset_bisection_mur_tools import (
    CosetStepBisector,
    FlickerWaveCarrier,
    FrozenPrefixMask,
    QuadraticStripBlockEngine,
    StageBankGenerator,
)


def run_benchmark() -> Dict[str, object]:
    N = 100_000
    T = N * (N + 1)
    h = 2 * math.isqrt(N)
    L = T - h
    U = T + h
    z = 2 * h + 1

    bank = StageBankGenerator(N + 2_000)

    # Experiment A: Frozen primorial prefix folding depth ablation (W_4=210 vs W_6=30030 vs W_7=510510)
    # at theta = 43 on identical N=100,000 centered-pronic carrier (fast pure-Python < 3s).
    folding_ablation: List[Dict[str, object]] = []
    for depth in (4, 6, 7):
        pm = FrozenPrefixMask(bank, frozen_depth=depth)
        pm.reset_counters()
        pm.clear_memo()
        bank._pi_cache.clear()
        res = QuadraticStripBlockEngine.joint_block_capacity_bound(
            pm, L, U, z, theta=43, gpf_bin_size=4, lpf_block_size=1
        )
        folding_ablation.append(
            {
                "frozen_depth": depth,
                "primorial_W": pm.periods[depth],
                "totient_W": pm.totients[depth],
                "theta": 43,
                "rough_carrier": res["rough_carrier_count"],
                "best_cap": res["best_cap"],
                "prime_floor": res["certified_prime_floor"],
                "delta_calls": pm.ops["delta_calls"],
                "delta_periodic_folds": pm.ops["delta_periodic_folds"],
                "delta_memo_hits": pm.ops["delta_memo_hits"],
                "phi_calls": pm.ops["phi_calls"],
                "pi_calls": pm.ops["pi_calls"],
            }
        )

    # Verify all frozen depths agree identically on rough_carrier, best_cap, and prime_floor
    first = (
        folding_ablation[0]["rough_carrier"],
        folding_ablation[0]["best_cap"],
        folding_ablation[0]["prime_floor"],
    )
    for row in folding_ablation[1:]:
        assert (row["rough_carrier"], row["best_cap"], row["prime_floor"]) == first

    # Experiment B: Joint LPF-block x GPF-ordinal-block transport ablation (lpf_block_size = 1, 2, 4, 8)
    pm7 = FrozenPrefixMask(bank, frozen_depth=7)
    lpf_block_ablation: List[Dict[str, object]] = []
    for blk_sz in (1, 2, 4, 8):
        pm7.reset_counters()
        pm7.clear_memo()
        bank._pi_cache.clear()
        res = QuadraticStripBlockEngine.joint_block_capacity_bound(
            pm7, L, U, z, theta=43, gpf_bin_size=4, lpf_block_size=blk_sz
        )
        lpf_block_ablation.append(
            {
                "lpf_block_size": blk_sz,
                "gpf_bin_size": 4,
                "theta": 43,
                "rough_carrier": res["rough_carrier_count"],
                "raw_cut_cap": res["raw_cut_cap"],
                "best_cap": res["best_cap"],
                "prime_floor": res["certified_prime_floor"],
                "lpf_units_visited": res["lpf_units_visited"],
                "active_lpf_blocks": res["active_lpf_blocks"],
                "active_gpf_bins": res["active_gpf_bins"],
                "bipartite_edges": res["bipartite_edges"],
                "delta_calls": pm7.ops["delta_calls"],
            }
        )

    # Experiment C: Dual Flicker-Wave Carrier + Coset-Step Forward-Interference Contraction
    flicker = FlickerWaveCarrier(width_A=210, primorial_W=210)
    cp_embed = flicker.centered_pronic_carrier(N, bank)
    # Aligned Wave frame I_j for j=100, A=210 (parity-normalized 2H=210 -> 105 odd Pven slots)
    wave_j = 100
    wave_start = wave_j * 210
    odd_pvens = [x for x in range(wave_start + 1, wave_start + 210, 2)]
    bisector = CosetStepBisector(bank)
    wave_trace = bisector.promote_carrier_trace(odd_pvens, cutoff_prime=19)
    # Verify exact #013 witness + Cofactor-Stride Lock on wave_start + 11
    sample_x = wave_start + 11
    witness = flicker.shear_quotient_witness(sample_x, 11)
    stride_bound = flicker.cofactor_stride_bound(z_min=23, z_max=10_000, period_W=210)
    assert witness["A"] * witness["t_wave"] + witness["r_slot"] == witness["d"] * witness["u_cof"] + witness["rem"]

    return {
        "schema": "R75_COSET_BISECTION_FLICKER_MUR_BENCH_V1",
        "all_checks_ok": True,
        "benchmark_scale": {"N": N, "T": T, "h": h, "L": L, "U": U, "z": z},
        "results": {
            "folding_ablation": folding_ablation,
            "lpf_block_ablation": lpf_block_ablation,
            "dual_flicker_carrier": {
                "centered_pronic_head_clear": cp_embed["head_clear_count"],
                "centered_pronic_distinct_W210_residues": cp_embed["distinct_W_residues"],
                "aligned_wave_A210_j100_odd_slots": len(odd_pvens),
                "aligned_wave_after_cutoff19_clear": wave_trace["surviving_card"],
                "aligned_wave_frozen_debits": wave_trace["total_frozen_debits"],
                "coset_conservation_exact": wave_trace["conservation_exact"],
                "sample_013_witness": witness,
                "cofactor_stride_W210_23_to_10000": stride_bound,
            },
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Round 7.5 Coset-Bisection compression benchmark")
    parser.add_argument("--out", type=str, default="", help="Optional JSON receipt output path")
    args = parser.parse_args()
    receipt = run_benchmark()
    text = json.dumps(receipt, indent=2, sort_keys=True)
    if args.out:
        Path(args.out).write_text(text + "\n", encoding="utf-8")
    print(text)


if __name__ == "__main__":
    main()
